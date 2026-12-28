module
public import Grid.Columns

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan} {T J : ℕ} {i : Arm}

def unused (p : Plan) (T r : ℕ) :=
  min (deficit (A p) (K p T) r) ((T:ℤ)-r)

lemma shortfall (hp : Legal R p) (hd : R.d ≤ T)
    (he : Zarm R p T i = T-(R.d:ℤ))
    (hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1)
    (x : ℕ → ℕ) (hx : ∀ j < J, x j ∈ free R p i T ∧
      after (free R p i T) (x j) = J-1-j ∧ x j + (J-j) ≤ D R i)
    (hi : ∀ j k, j < k → k < J → x j < x k) :
    let y := fun j => tested p i (x j) (height J j)
    (∑ j ∈ range J, (height J j:ℤ)) - (∑ j ∈ range J, (y j:ℤ)) - J ≤
      ∑ r ∈ range T, unused p T r := by
  intro y
  let s := (range J).filter (fun j => y j < height J j)
  let r (j : ℕ) := x j + y j - 1
  have hb : ∀ j ∈ s, r j < T ∧ P p i (r j) ≤ y j ∧ 1 ≤ x j ∧
      x j + height J j ≤ T := by
    intro j h
    obtain ⟨hj,hy⟩ := mem_filter.mp h
    rw [mem_range] at hj
    have hh := hx j hj
    have := dims R i
    have := (mem_Ico.mp (mem_sdiff.mp hh.1).1).1
    refine ⟨?_,fails hy,by omega,?_⟩ <;> unfold r height at * <;> omega
  have mono : ∀ j ∈ s, ∀ k ∈ s, j < k → r j < r k := by
    intro j h k g hj
    have he' := hi j k hj (mem_range.mp (mem_filter.mp g).1)
    have h1 := hb j h
    have h2 := hb k g
    have hy : y j ≤ y k := by
      by_contra! hn
      have hh := passes (show y k < tested p i (x j) (height J j) from hn)
      have hu := P_mono p i (show x j + y k - 1 ≤ r k by unfold r; omega)
      omega
    unfold r; omega
  let loss := fun j => (height J j:ℤ) - y j - 1
  have he' : ∑ j ∈ s, loss j ≤ ∑ u ∈ range T, unused p T u := by
    apply sum_inject (f:=r)
    · exact fun j h => mem_range.mpr (hb j h).1
    · intro j h k g heq
      rcases lt_trichotomy j k with h'|h'|h'
      · exact ((mono j h k g h').ne heq).elim
      · exact h'
      · exact ((mono k g j h h').ne heq.symm).elim
    · intro j h
      obtain ⟨hr,hf,h1,h2⟩ := hb j h
      have hpos := mem_range.mp (mem_filter.mp h).1
      obtain ⟨hx',ha,_⟩ := hx j hpos
      have hh := failed_bound hp he hj hx' hpos ha hr (show r j = x j + y j - 1 from rfl) hf
      have : height J j ≤ j+1 := min_le_left _ _
      have : r j = x j + y j - 1 := rfl
      unfold loss unused; omega
    · intro u hu
      rw [mem_range] at hu
      unfold unused deficit; omega
  have hsub : ∑ j ∈ range J, loss j ≤ ∑ j ∈ s, loss j := by
    unfold s
    rw [sum_filter]
    apply sum_le_sum
    intro j _
    unfold loss
    split <;> omega
  unfold loss at hsub he'
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hsub
  exact hsub.trans he'

lemma credit (hp : Legal R p) (T : ℕ) :
    H p T ^ 2 - 2*H p T + 4*(∑ r ∈ range T, unused p T r) ≤ 4*C p T := by
  obtain ⟨h1,_,h2⟩ := rank hp T
  have he : (∑ r ∈ range T, unused p T r) +
      (∑ r ∈ range T, max (deficit (A p) (K p T) r - ((T:ℤ)-r)) 0) =
      ∑ r ∈ range T, deficit (A p) (K p T) r := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro r _; unfold unused; omega
  omega

lemma comeback (hp : Legal R p) (hd : R.d ≤ T) (ht : T < R.N)
    (he : Zarm R p T i = T-(R.d:ℤ))
    (hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1) :
    (J:ℤ)^2 - 1 - 4*J + H p T ^ 2 - 2*H p T ≤ 4*(X R p + C p T) := by
  obtain ⟨x,hx,hi⟩ := select_columns hp he hj
  let y := fun j => tested p i (x j) (height J j)
  have hq : (qLen p i T:ℤ) + eta R i ≤ T-(R.d:ℤ) := by
    have hu := U_nn hp i T
    have := KW_nn p T
    unfold U at hu; unfold Zarm at he
    omega
  have hl : 0 ≤ L R p T := count_nn _
  have hb : ∑ j ∈ range J, (y j:ℤ) ≤ X R p := by
    apply burn hp ht.le i J x y (fun j h => (hx j h).1)
    · intro j h k g e
      have := mem_range.mp h
      have := mem_range.mp g
      rcases lt_trichotomy j k with h'|h'|h'
      · exact ((hi j k h' (by omega)).ne e).elim
      · exact h'
      · exact ((hi k j h' (by omega)).ne e.symm).elim
    · have := dims R i; unfold Board.N at ht; omega
    · intro j _
      have hh : y j ≤ height J j := min_le_left _ _
      unfold Board.N at hj
      unfold height at hh; omega
    · intro j h
      have hh : y j ≤ height J j := min_le_left _ _
      have := (hx j h).2.2
      have hh' := hh.trans (show height J j ≤ J-1-j from min_le_right _ _)
      have hh'' : J-1-j+1 = J-j := by omega
      have := dims R i
      unfold eta at hq; omega
    · exact fun _ _ _ h => passes h
  have hs := shortfall hp hd he hj x hx hi
  change (∑ j ∈ range J, (height J j:ℤ)) - (∑ j ∈ range J, (y j:ℤ)) - J ≤ _ at hs
  have := height_sum J
  have := credit hp T
  omega

lemma target (hp : Legal R p) (hd : R.d ≤ T) (ht : T < R.N)
    (hg : Good R p T) (hf : ¬Good R p (T+1)) :
    let w := R.N-T
    max ((w:ℤ)-L R p T) 0 ^ 2 + H p T ^ 2 ≤ 4*(X R p + C p T) + 8*R.N := by
  intro w
  have hw : (w:ℤ) = R.N - (T:ℤ) := by unfold w; omega
  have hh := H_range hp T
  have hl : 0 ≤ L R p T := count_nn _
  have hq := q_bound hp le_rfl ht.le
  by_cases h : (w:ℤ) ≤ H p T + 1
  · have hr := (rank hp T).2.1
    have hx : 0 ≤ X R p := count_nn _
    have hs := pow_le_pow_left₀ (show (0:ℤ) ≤ max ((w:ℤ)-L R p T) 0 by omega)
      (show max ((w:ℤ)-L R p T) 0 ≤ H p T+1 by omega) 2
    linarith
  have hex : ∃ i, Zarm R p T i = T-(R.d:ℤ) := by
    by_contra! hn
    apply hf
    constructor
    · intro i
      have := hn i
      have := hg.1 i
      have := Z_mono (show T ≤ T+1 by omega) R p i
      have := K_mono p (show T ≤ T+1 by omega)
      omega
    · have := A_mono p (show T ≤ T+1 by omega)
      have := K_mono p (show T ≤ T+1 by omega)
      have := R.ab
      have := R.bc
      have := R.cd
      unfold H at h
      unfold Board.N at hw
      omega
  obtain ⟨i,hi⟩ := hex
  let J := ((w:ℤ)-L R p T-1).toNat
  have hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1 := by unfold J; omega
  have hc := comeback hp hd ht hi hj
  rw [show max ((w:ℤ)-L R p T) 0 = J+1 by omega]
  have h1 : (J:ℤ)+1 ≤ R.N := by omega
  have h2 : H p T ≤ R.N := by omega
  linarith only [hc,h1,h2]

end
end Grid
