module
public import Grid.Basic

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

/-- Prefix accounting. Index zero is the first round after the transition. -/
lemma late_prefix (e m : ℕ → ℤ) (g L : ℤ) (w : ℕ)
    (step : ∀ i < w, 0 ≤ m i ∧ (e i ≤ 1 ∨
      (1 ≤ m i ∧ e i ≤ i+1 - (∑ r ∈ range i, m r) - L) ∨
      (2 ≤ m i ∧ e i ≤ 2*((i:ℤ)+1) - (∑ r ∈ range i, m r) - L + g))) :
    ∃ u v z : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ z ∧ (w:ℤ) = u+v+z ∧
      u+2*v ≤ ∑ r ∈ range w, m r ∧
      ∑ i ∈ range w, e i ≤ z + u*(z+1-L) + v*(2*z+u+2-L+g) := by
  induction w with
  | zero => exact ⟨0,0,0, by simp⟩
  | succ w ih =>
    obtain ⟨u,v,z,hu,hv,hz,hw,hm,he⟩ := ih (fun i h => step i (by omega))
    obtain ⟨hn,h⟩ := step w (by omega)
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    rcases h with h|⟨hm',h⟩|⟨hm',h⟩
    · exact ⟨u,v,z+1,hu,hv,by omega,by omega,by omega,by linarith⟩
    · exact ⟨u+1,v,z,by omega,hv,hz,by omega,by omega,by linarith⟩
    · exact ⟨u,v+1,z,hu,by omega,hz,by omega,by omega,by linarith⟩

lemma late_sum (e m : ℕ → ℤ) (g L H : ℤ) (w : ℕ) (hg : w + g ≤ H)
    (step : ∀ i < w, 0 ≤ m i ∧ (e i ≤ 1 ∨
      (1 ≤ m i ∧ e i ≤ i+1 - (∑ r ∈ range i, m r) - L) ∨
      (2 ≤ m i ∧ e i ≤ 2*((i:ℤ)+1) - (∑ r ∈ range i, m r) - L + g))) :
    4 * ∑ i ∈ range w, e i ≤ 8*w + max ((w:ℤ)-L) 0 ^ 2 + H^2 := by
  obtain ⟨u,v,z,hu,hv,hz,hw,_,he⟩ := late_prefix e m g L w step
  have hp : 4*((w:ℤ)-z)*(z-L) ≤ max ((w:ℤ)-L) 0 ^ 2 := by
    by_cases hl : L ≤ (w:ℤ)
    · rw [max_eq_left (by omega)]
      linarith only [sq_nonneg ((w:ℤ)+L-2*z)]
    · rw [max_eq_right (by omega)]
      have h := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ (w:ℤ)-z by omega) (show z-L ≤ 0 by omega)
      linarith
  have hv' : 4*v*((w:ℤ)+g-v) ≤ H^2 := by
    linarith only [mul_le_mul_of_nonneg_left hg hv, sq_nonneg (H-2*v)]
  rw [hw] at hp hv' ⊢
  linarith only [he, hp, hv', hu, hz]

end
end Grid
