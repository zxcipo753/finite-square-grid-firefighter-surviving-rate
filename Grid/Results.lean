module
public import Grid.Rate
public import Grid.Coordinates

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan} {T t : ℕ}

lemma earliest {v : Point} (hv : v ∈ R.sites) :
    ¬shadow p v ↔ fire R p (rad v) v := by
  refine ⟨clear_fire hv,fun h hn => hn ?_⟩
  suffices ∀ u w, fire R p u w → Burns (fun _ => True) p u w from this _ _ h
  intro u
  induction u with
  | zero => exact fun _ h' => h'
  | succ u ih =>
    intro w h'
    rw [fire,Burns] at h'
    rw [Burns]
    rcases h' with h'|⟨_,hh,z,hz,h'⟩
    · exact Or.inl (ih _ h')
    · exact Or.inr ⟨trivial,hh,z,hz,ih _ h'⟩

/-- Lemma 3. A clear gap separates each pair of consecutive axes. -/
theorem lemma3 (hp : Legal R p) (t : ℕ) :
    (∀ i, ∃ j ≤ t, ¬shadow p (ray i t j)) ∧
    (∀ i, P p i t + P p (rev i) t ≤ t) ∧
    A p t + f p t = (t:ℤ)-Q p t-K p t-W p t ∧ 0 ≤ f p t ∧ (m p t = 0 ↔ f p t = 0) :=
  ⟨fun i => ⟨_,arm_gap (propagation hp t).2 i,head_clear hp i t⟩,runs hp t⟩

def Z (R : Board) (p : Plan) (t : ℕ) :=
  (univ.image (Zarm R p t)).min' (univ_nonempty.image _)

/-- Lemma 4. Visibility is tested on the closed board, using both arms at each axis. -/
theorem lemma4 (hp : Legal R p) (ht : t ≤ R.N) :
    (t ≤ R.d → excess R p t ≤ -Q p t-W p t) ∧
    (R.d < t →
      ((∃ i j, i ≠ j ∧ visible R p t i ∧ visible R p t j) →
        excess R p t ≤ 1-Q p t-W p t) ∧
      ((∃! i, visible R p t i) →
        excess R p t ≤ t-(R.d:ℤ)-Z R p t-Q p t-W p t ∧
        (1 < excess R p t → 1 ≤ m p t)) ∧
      ((∀ i, ¬visible R p t i) →
        excess R p t ≤ 2*(t-(R.d:ℤ))-A p t-K p t-Q p t-W p t ∧
        (1 < excess R p t → 2 ≤ m p t))) := by
  refine ⟨clip_early hp,fun hd => ⟨?_,?_,clip_none hp hd ht⟩⟩
  · rintro ⟨i,j,hij,hi,hj⟩
    exact clip_many hp hd hij hi hj
  · rintro ⟨i,hi,hu⟩
    have hz : Z R p t ≤ Zarm R p t i := min'_le _ _ (mem_image_of_mem _ (mem_univ _))
    obtain ⟨h1,h2⟩ := clip_one hp hd ht hi hu
    exact ⟨by omega,h2⟩

/-- Lemma 7, specialized to the first failed tests in the selected columns.
Column j in the code has rank j+1 in the paper. -/
theorem lemma7 (hp : Legal R p) (hd : R.d ≤ T) (ht : T < R.N) (i : Arm)
    (he : Zarm R p T i = T-(R.d:ℤ))
    (J : ℕ) (hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1)
    (x : ℕ → ℕ) (hx : ∀ j < J, x j ∈ free R p i T ∧ x j + (J-j) ≤ D R i)
    (hi : ∀ j k, j < k → k < J → x j < x k) :
    let y := fun j => tested p i (x j) (height J j)
    (∀ j < J, (y j:ℤ) ≤ count ((returned R p T).filter fun v => xSigned i v = (x j : ℤ))) ∧
    ∑ j ∈ range J, (y j:ℤ) ≤ X R p := by
  intro y
  have hq : (qLen p i T:ℤ) + eta R i ≤ T-(R.d:ℤ) := by
    have hu := U_nn hp i T
    have := KW_nn p T
    unfold U at hu; unfold Zarm at he
    omega
  have hh := dims R i
  have hl : 0 ≤ L R p T := count_nn _
  have ha : qLen p i T+1 ≤ R.a := by unfold Board.N at ht; omega
  have hy : ∀ j < J, y j ≤ R.a := by
    intro j _
    have hm : y j ≤ height J j := min_le_left _ _
    unfold height at hm
    unfold Board.N at hj
    omega
  have htime : ∀ j < J, x j + qLen p i T + 1 + y j ≤ T := by
    intro j h
    have hm : y j ≤ height J j := min_le_left _ _
    have := hm.trans (show height J j ≤ J-1-j from min_le_right _ _)
    have := (hx j h).2
    unfold eta at hq
    omega
  refine ⟨fun j h => burn_column hp ht.le (hx j h).1 ha (hy j h) (htime j h)
    (fun _ h' => passes h'),?_⟩
  apply burn hp ht.le i J x y (fun j h => (hx j h).1) _ ha hy htime (fun _ _ _ h => passes h)
  intro j h k g e
  rcases lt_trichotomy j k with h'|h'|h'
  · exact ((hi j k h' (mem_range.mp g)).ne e).elim
  · exact h'
  · exact ((hi k j h' (mem_range.mp h)).ne e.symm).elim

end
end Grid
