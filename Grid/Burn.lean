module
public import Grid.Marks

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan} {T : ℕ} {i : Arm} {x y : ℕ}

/-- A clear entrance below the attached rows. -/
lemma entrance (hp : Legal R p) (hx : 1 ≤ x) (hT : x + qLen p i T + 1 ≤ T)
    (h0 : 0 < P p i (x-1)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ qLen p i T+1 ∧ ¬shadow p (loc i x (-(k:ℤ))) ∧
      ∀ j, 1 ≤ j → j < k → j ≤ qLen p i (x+j) := by
  let good := fun j : ℕ => j ≤ qLen p i (x+j)
  let k := firstGap good (qLen p i T+1)
  have hk : k ≤ qLen p i T+1 := by
    apply gap_le
    have := q_mono p i (show x+(qLen p i T+1) ≤ T by omega)
    unfold good
    omega
  have hn : ¬good k := (gap_spec _ _).resolve_left (not_lt.mpr hk)
  have hl : 1 ≤ k := by unfold good at hn; omega
  have hprev : k-1 ≤ qLen p i (x+(k-1)) :=
    (before_gap (show k-1 < firstGap good (qLen p i T+1) by change k-1 < k; omega)).2
  have hq := q_mono p i (show x+(k-1) ≤ x+k by omega)
  have hpos := (flip_P p i (x-1)).mpr h0
  have hmono := P_mono p (flip i) (show x-1 ≤ x+k by omega)
  have he : k = P p (flip i) (x+k) := by
    unfold good at hn; unfold qLen at hn hprev hq; omega
  refine ⟨k,hl,hk,?_,fun j _ hj => (before_gap hj).2⟩
  have h := head_clear hp (flip i) (x+k)
  rwa [← he,on_row,flip_loc] at h

def returned (R : Board) (p : Plan) (T : ℕ) :=
  ball R.N (fun v => onBoard R p v ∧ fire R p T v)
def X (R : Board) (p : Plan) :=
  count (ball R.N (fun v => onBoard R p v ∧ ∃ t, fire R p t v))

lemma burn_column (hp : Legal R p) (ht : T ≤ R.N) (hx : x ∈ free R p i T)
    (ha : qLen p i T+1 ≤ R.a) (hy : y ≤ R.a)
    (htime : x + qLen p i T + 1 + y ≤ T)
    (hpass : ∀ j < y, j < P p i (x+j-1)) :
    (y:ℤ) ≤ count ((returned R p T).filter fun v => xSigned i v = (x : ℤ)) := by
  by_cases hz : y = 0
  · rw [hz,Nat.cast_zero]; exact count_nn _
  have hxd := mem_Ico.mp (mem_sdiff.mp hx).1
  obtain ⟨k,hk,hq,hc,hbelow⟩ := entrance hp hxd.1 (by omega : x + qLen p i T + 1 ≤ T)
    (by simpa using hpass 0 (by omega))
  let v (j : ℕ) := loc i x ((j:ℤ)-k)
  have hs : ∀ j ≤ y, v j ∈ R.sites := by
    intro j hj
    have := dims R (rev i)
    have := dims R (rev (flip i))
    have he : D R (flip i) = D R i := by
      obtain ⟨q,b⟩ := i; cases b <;> simp [D,flip]
    unfold v
    by_cases h : k ≤ j
    · rw [loc_board (by omega) (by omega)]
      omega
    · rw [show (j:ℤ)-k = -((k:ℤ)-j) by omega,← flip_loc,loc_board (by omega) (by omega)]
      omega
  have seg : ∀ j, 1 ≤ j → j ≤ y → shadow p (v j) ∧ ¬eff p (v j) := by
    intro j hj h
    unfold v
    by_cases hkj : j < k
    · let z := k-j
      have hz1 : 1 ≤ z := by unfold z; omega
      have hzk : z < k := by unfold z; omega
      have hb := hbelow z hz1 hzk
      rw [show (j:ℤ)-k = -(z:ℤ) by unfold z; omega,← flip_loc]
      constructor
      · have hh : z < P p (flip i) (x+z) := by unfold qLen at hb; omega
        have hh' := (head_mem hh).2
        rwa [on_row] at hh'
      · intro he
        have hm := mark_eff hz1 hxd.1 (by omega : x+z ≤ T) hb he
        have hmem : z ∈ Icc 1 (qLen p i T) := mem_Icc.mpr (by omega)
        exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_image.mpr ⟨z,hmem,hm⟩))
    · let z := j-k
      have hh := propagate_site (hpass z (by unfold z; omega))
      rw [show x+z-1+1=x+z by omega,on_row] at hh
      rw [show (j:ℤ)-k = (z:ℤ) by unfold z; omega]
      exact ⟨hh.2,fun he => hh.1 he.1⟩
  have hf : ∀ j ≤ y, fire R p (x+k+j) (v j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := clear_fire (R:=R) (p:=p) (hs 0 (by omega))
        (by simpa [v] using hc)
      have hr : rad (v 0) = x+k := by unfold v; rw [loc_rad]; omega
      rwa [hr] at h
    | succ j ih =>
      intro hj
      have hpr := available hx (hs _ hj) (seg _ (by omega) hj).2
      have had : Adj (v j) (v (j+1)) := by
        unfold v
        rw [show (↑(j+1):ℤ)-k = (j:ℤ)-k+1 by omega]
        exact loc_adj _ _ _
      unfold fire
      rw [Nat.add_succ,Burns]
      exact .inr ⟨hs _ hj,fun h => hpr ⟨h.1,h.2.trans (by omega)⟩,_,had,ih (by omega)⟩
  have hcard : (Icc 1 y).card ≤ ((returned R p T).filter fun u => xSigned i u = (x : ℤ)).card := by
    apply card_le_card_of_injOn v
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      have hb := hf j h2
      have hr := speed hb
      exact mem_filter.mpr ⟨mem_ball.mpr ⟨by omega,⟨(seg _ h1 h2).1, hs _ h2⟩,
        persists hb (by omega)⟩,xSigned_loc ..⟩
    · intro j _ l _ e
      have he : (j:ℤ)-k = (l:ℤ)-k := (loc_inj e).2
      omega
  rw [Nat.card_Icc] at hcard
  unfold count; omega

lemma burn (hp : Legal R p) (ht : T ≤ R.N) (i : Arm) (J : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ j < J, x j ∈ free R p i T)
    (hi : Set.InjOn x (range J))
    (ha : qLen p i T+1 ≤ R.a)
    (hy : ∀ j < J, y j ≤ R.a)
    (htime : ∀ j < J, x j + qLen p i T + 1 + y j ≤ T)
    (hpass : ∀ j < J, ∀ z < y j, z < P p i (x j+z-1)) :
    ∑ j ∈ range J, (y j:ℤ) ≤ X R p := by
  let col j := (returned R p T).filter fun v => xSigned i v = (x j : ℤ)
  have hd : (range J : Set ℕ).PairwiseDisjoint col := by
    intro j hj k hk hne
    rw [Function.onFun,disjoint_left]
    intro v hv hw
    exact hne (hi hj hk (Int.ofNat.inj ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2)))
  have hs : (range J).biUnion col ⊆
      ball R.N (fun v => onBoard R p v ∧ ∃ t, fire R p t v) := by
    intro v hv
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hv
    obtain ⟨hr,hb,hf⟩ := mem_ball.mp (mem_filter.mp h).1
    exact mem_ball.mpr ⟨hr,hb,T,hf⟩
  apply le_trans _ (count_le hs)
  rw [count,card_biUnion hd,Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  exact burn_column hp ht (hx j hj) ha (hy j hj) (htime j hj) (hpass j hj)

end
end Grid
