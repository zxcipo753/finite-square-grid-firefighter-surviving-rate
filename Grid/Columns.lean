module
public import Grid.Burn

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def after (s : Finset ℕ) (x : ℕ) := (s.filter (fun z => x < z)).card

lemma rank_right (s : Finset ℕ) (h : ∀ z ∈ s, 0 < z) (k : ℕ) (hk : k < s.card) :
    ∃ x ∈ s, after s x = k := by
  have he : ∃ x, after s x ≤ k := by
    let x := s.max' (card_pos.mp (by omega))
    have hh : s.filter (fun z => x < z) = ∅ :=
      eq_empty_of_forall_notMem fun z hz =>
        (not_lt.mpr (show z ≤ x from le_max' s z (mem_filter.mp hz).1)) (mem_filter.mp hz).2
    exact ⟨x, by simp [after,hh]⟩
  let x := Nat.find he
  have hx : after s x ≤ k := Nat.find_spec he
  have h0 : 0 < x := by
    by_contra! hn
    rw [show x = 0 by omega,after,filter_true_of_mem h] at hx
    omega
  have h1 : k < after s (x-1) :=
    lt_of_not_ge (Nat.find_min he (show x-1 < x by omega))
  have sub : s.filter (fun z => x-1 < z) ⊆ insert x (s.filter (fun z => x < z)) := by
    intro z hz
    obtain ⟨hs,hz⟩ := mem_filter.mp hz
    by_cases e : z=x
    · rw [e]; exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hs,by omega⟩)
  have hh := (card_le_card sub).trans (card_insert_le _ _)
  unfold after at hx h1 ⊢
  refine ⟨x,?_,by omega⟩
  by_contra hn
  have ss : s.filter (fun z => x-1 < z) ⊆ s.filter (fun z => x < z) := by
    intro z hz
    obtain ⟨hs,hz⟩ := mem_filter.mp hz
    have : z ≠ x := by rintro rfl; contradiction
    exact mem_filter.mpr ⟨hs,by omega⟩
  have := card_le_card ss
  omega

def height (J j : ℕ) := min (j+1) (J-1-j)
def tested (p : Plan) (i : Arm) (x h : ℕ) :=
  min h (firstGap (fun y => y < P p i (x+y-1)) h)
lemma passes {p : Plan} {i : Arm} {x h y : ℕ} (hy : y < tested p i x h) :
    y < P p i (x+y-1) := (before_gap (lt_min_iff.mp hy).2).2

lemma fails {p : Plan} {i : Arm} {x h : ℕ} (hy : tested p i x h < h) :
    P p i (x + tested p i x h - 1) ≤ tested p i x h := by
  have hh := gap_spec (fun y => y < P p i (x+y-1)) h
  unfold tested at *
  rw [min_eq_right (by omega : firstGap (fun y => y < P p i (x+y-1)) h ≤ h)]
  omega

lemma height_sum (J : ℕ) :
    (J:ℤ)^2 - 1 ≤ 4 * ∑ j ∈ range J, (height J j:ℤ) := by
  let u := J/2
  let v := J-u
  have h : u+v = J := by unfold v u; omega
  have hs : ∑ j ∈ range J, (height J j:ℤ) =
      (∑ j ∈ range u, ((j:ℤ)+1)) + ∑ j ∈ range v, ((v:ℤ)-1-j) := by
    conv_lhs => arg 1; rw [← h]
    rw [sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      unfold height u at *
      omega
    · apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      unfold height v u at *
      omega
  rw [hs,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul]
  have hh : (J:ℤ) = u + (v:ℤ) := by omega
  have hv : (v:ℤ) = u ∨ (v:ℤ) = u+1 := by unfold v u; omega
  have hu := twice_sum u
  have hw := twice_sum v
  rw [hh]
  rcases hv with hv|hv <;> rw [hv] at hw ⊢ <;> linarith

variable {R : Board} {p : Plan} {T : ℕ} {i : Arm} {J : ℕ}

lemma select_columns (hp : Legal R p)
    (he : Zarm R p T i = T-(R.d:ℤ))
    (hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1) :
    ∃ x : ℕ → ℕ, (∀ j < J, x j ∈ free R p i T ∧
      after (free R p i T) (x j) = J-1-j ∧ x j + (J-j) ≤ D R i) ∧
      (∀ j k, j < k → k < J → x j < x k) := by
  let s := free R p i T
  have hc : J ≤ s.card := by
    have hh : Ico 1 (D R i) ⊆ s ∪ blocked R p i T := by
      intro z hz
      by_cases h : z ∈ blocked R p i T
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
    have h := (card_le_card hh).trans (card_union_le _ _)
    rw [Nat.card_Ico] at h
    have hb := blocked_bound R p i T
    have hu := U_nn hp i T
    have := KW_nn p T
    have := R.ab
    have := R.bc
    have := R.cd
    unfold count at hb
    unfold Board.N at hj
    unfold U at hu
    unfold Zarm eta at he
    omega
  have ex : ∀ j < J, ∃ x ∈ s, after s x = J-1-j :=
    fun j hj' => rank_right s (fun z hz => (mem_Ico.mp (mem_sdiff.mp hz).1).1) _ (by omega)
  choose! x hx using ex
  refine ⟨x,?_,?_⟩
  · intro j hj'
    obtain ⟨h1,h2⟩ := hx j hj'
    refine ⟨h1,h2,?_⟩
    have hs : s.filter (fun z => x j < z) ⊆ Ico (x j+1) (D R i) := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact mem_Ico.mpr ⟨hz',(mem_Ico.mp (mem_sdiff.mp hz).1).2⟩
    have h := card_le_card hs
    rw [Nat.card_Ico] at h
    have := (mem_Ico.mp (mem_sdiff.mp h1).1).2
    unfold after at h2
    omega
  · intro j k hj' hk
    by_contra! hn
    have hh : after s (x j) ≤ after s (x k) :=
      card_le_card (fun z h => mem_filter.mpr ⟨(mem_filter.mp h).1,hn.trans_lt (mem_filter.mp h).2⟩)
    rw [(hx j (by omega)).2,(hx k hk).2] at hh
    omega

lemma failed_bound (hp : Legal R p)
    (he : Zarm R p T i = T-(R.d:ℤ))
    (hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1)
    {x j y r : ℕ} (hx : x ∈ free R p i T) (hpos : j < J)
    (ha : after (free R p i T) x = J-1-j)
    (hr : r < T) (hr' : r = x+y-1) (hf : P p i r ≤ y) :
    (j:ℤ) - y ≤ deficit (A p) (K p T) r := by
  have hs : Ico (x+1) (D R i) ⊆
      ((free R p i T).filter fun z => x < z) ∪ ((blocked R p i T).filter fun z => x < z) := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_Ico.mp hz
    by_cases h : z ∈ blocked R p i T
    · exact mem_union_right _ (mem_filter.mpr ⟨h,h1⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,h2⟩,h⟩,h1⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hh
  have hb := blocked_right (i:=i) hp hr.le hr'
  have hu := U_mono p i hr.le
  have := (mem_Ico.mp (mem_sdiff.mp hx).1).1
  have := R.ab
  have := R.bc
  have := R.cd
  unfold after at ha
  unfold count at hb
  unfold U at hu
  unfold Zarm eta at he
  unfold Board.N at hj
  unfold deficit
  omega

end
end Grid
