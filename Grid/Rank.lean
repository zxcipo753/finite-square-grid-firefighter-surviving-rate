module
public import Grid.Basic

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def deficit (A : ℕ → ℤ) (K : ℤ) (r : ℕ) : ℤ := max ((r:ℤ) - A r - K) 0

lemma rank_index (K : ℕ → ℤ) (h0 : K 0 = 0)
    (hs : ∀ i, K (i+1) = K i ∨ K (i+1) = K i + 1)
    (r : ℕ) (j : ℤ) (hj : 0 < j) (hr : j ≤ r - K r) :
    ∃ h ≤ r, 0 < h ∧ K (h+1) = K h ∧ h - K h = j ∨
    (h = r ∧ h - K h = j) := by
  induction r with
  | zero => simp [h0] at hr; omega
  | succ r ih =>
    have hh := hs r
    by_cases e : j = (r:ℤ)+1-K (r+1)
    · exact ⟨r+1, le_rfl, Or.inr ⟨rfl, by omega⟩⟩
    obtain ⟨i, hi, he⟩ := ih (by omega)
    rcases he with he|⟨rfl,h⟩
    · exact ⟨i, by omega, Or.inl he⟩
    · exact ⟨i, by omega, Or.inl ⟨by by_cases hc : i = 0; subst i; all_goals omega,
        by omega, h⟩⟩

lemma rank_sum (A K cost : ℕ → ℤ) (T : ℕ)
    (ha : Monotone A) (ha0 : 0 ≤ A 0)
    (h0 : K 0 = 0) (hk : Monotone K)
    (hs : ∀ i, K (i+1) = K i ∨ K (i+1) = K i + 1)
    (hc : ∀ i, 0 ≤ cost i)
    (he : ∀ i, K (i+1) = K i → (i:ℤ) - K i - A i ≤ cost i) :
    ∑ r ∈ range T, deficit A (K T) r ≤ ∑ i ∈ range T, cost (i+1) := by
  let s := (range T).filter (fun r : ℕ => K T < (r:ℤ))
  have ex : ∀ r ∈ s, ∃ h : ℕ, 0 < h ∧ h ≤ r ∧ K (h+1) = K h ∧
      (h:ℤ) - K h = r - K T := by
    intro r hr
    obtain ⟨hr,hj⟩ := mem_filter.mp hr
    have hrt := mem_range.mp hr
    have hh := hk (show r+1 ≤ T by omega)
    obtain ⟨i, hi, h⟩ := rank_index K h0 hs (r+1) (r-K T) (by omega) (by omega)
    rcases h with ⟨hp,hs',he'⟩|⟨rfl,he'⟩
    · exact ⟨i,hp,by by_cases h' : i = r+1; subst i; all_goals omega,hs',he'⟩
    · omega
  choose! f hf using ex
  have eq : ∑ r ∈ range T, deficit A (K T) r = ∑ r ∈ s, deficit A (K T) r := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro r hr h
    have hn : ¬ K T < (r:ℤ) := fun h' => h (mem_filter.mpr ⟨hr,h'⟩)
    have := ha (Nat.zero_le r)
    unfold deficit
    omega
  rw [eq]
  apply sum_inject (f := fun r => f r - 1)
  · intro r hr
    have := hf r hr
    have := mem_range.mp (mem_filter.mp hr).1
    rw [mem_range]
    omega
  · intro i hi j hj hij
    have := hf i hi
    have := hf j hj
    change f i - 1 = f j - 1 at hij
    have h : f i = f j := by omega
    have := congrArg K h
    omega
  · intro r hr
    obtain ⟨hp,hl,hs',eq'⟩ := hf r hr
    rw [Nat.sub_add_cancel hp]
    have := he _ hs'
    have := ha hl
    have := hc (f r)
    unfold deficit
    omega
  · exact fun _ _ => hc _

lemma tail_linear (T m : ℕ) (hm : m ≤ T) (g : ℕ → ℤ) (hn : ∀ i, 0 ≤ g i)
    (a b : ℤ) (hl : ∀ i < T, a - b * (T - (i:ℤ)) ≤ g i) :
    2 * a * m - b * m * (m + (1:ℤ)) ≤ 2 * ∑ i ∈ range T, g i := by
  have h : ∑ i ∈ range m, (a - b * ((i:ℤ)+1)) ≤ ∑ i ∈ range T, g i := by
    apply sum_inject (f := fun i => T-1-i)
    · simp only [mem_range]; intros; omega
    · intro i hi j hj e
      simp only [Finset.mem_coe, mem_range] at hi hj
      dsimp at e
      omega
    · intro i hi
      rw [mem_range] at hi
      have hh := hl (T-1-i) (by omega)
      rwa [show (T:ℤ) - ↑(T-1-i) = i+1 by omega] at hh
    · exact fun i _ => hn i
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul] at h
  linarith only [h, congrArg (fun z => b*z) (twice_sum m)]

lemma deficit_bounds (A : ℕ → ℤ) (K : ℤ) (T : ℕ)
    (ha : Monotone A) (H : ℤ) (hh : H = T - K - A T) (ht : H ≤ T) (hn : 0 ≤ H) :
    H*(H-1) ≤ 2 * ∑ r ∈ range T, deficit A K r ∧
    H^2-2*H ≤ 4 * ∑ r ∈ range T, max (deficit A K r - ((T:ℤ)-r)) 0 := by
  constructor
  · have h := tail_linear T H.toNat (by omega) (deficit A K)
      (fun _ => le_max_right _ _) H 1 (by
        intro i hi
        have := ha hi.le
        unfold deficit
        omega)
    rw [Int.toNat_of_nonneg hn] at h
    linarith
  · let m := (H/2).toNat
    have h := tail_linear T m (by unfold m; omega)
      (fun r => max (deficit A K r - ((T:ℤ)-r)) 0) (fun _ => le_max_right _ _) H 2 (by
        intro i hi
        have := ha hi.le
        unfold deficit
        omega)
    have hm : H = 2*m ∨ H = 2*m+1 := by unfold m; omega
    rcases hm with hm|hm <;> rw [hm] at h ⊢ <;> linarith

end
end Grid
