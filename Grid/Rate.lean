module
public import Grid.Pointwise
public import Grid.Average
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def savedTotal (n : ℕ) := ∑ x : Source n, optimum (sourceBoard x)

/-- Uniform average of the optimal saved fraction, with a separate optimum for each source. -/
def rate (n : ℕ) : ℝ := (savedTotal n : ℝ) / (n:ℝ)^4

lemma total_bounds {n : ℕ} (hn : 2 ≤ n) :
    5*(n:ℤ)^4 - 56*(n:ℤ)^3 ≤ 8*savedTotal n ∧
    8*savedTotal n ≤ 5*(n:ℤ)^4 + 56*(n:ℤ)^3 := by
  have hh := base_average hn
  dsimp only at hh
  have hl : ∑ x : Source n, (sourceBoard x).B ≤ savedTotal n :=
    sum_le_sum fun _ _ => (pointwise_board _).1
  have hu : savedTotal n ≤ ∑ x : Source n, ((sourceBoard x).B + 5*(n:ℤ)) := by
    apply sum_le_sum
    intro x _
    have hs := source_n x
    unfold Board.n at hs
    have := (pointwise_board (sourceBoard x)).2
    omega
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hu
  simp only [Source,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hu
  have hp : 0 ≤ (n:ℤ)^3 := by positivity
  constructor <;> linarith

/-- Corollary 2, explicit error. -/
theorem rate_bound {n : ℕ} (hn : 2 ≤ n) : |rate n - 5/8| ≤ 7/(n:ℝ) := by
  have h1 : 5*(n:ℝ)^4 - 56*(n:ℝ)^3 ≤ 8*(savedTotal n:ℝ) := by
    exact_mod_cast (total_bounds hn).1
  have h2 : 8*(savedTotal n:ℝ) ≤ 5*(n:ℝ)^4 + 56*(n:ℝ)^3 := by
    exact_mod_cast (total_bounds hn).2
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [rate,abs_le]
  constructor <;> field_simp <;> linarith

open Filter Topology

/-- Corollary 2, convergence along the natural numbers. -/
theorem rate_limit : Tendsto rate atTop (𝓝 (5/8)) := by
  have h : Tendsto (fun n : ℕ => 7/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun _ : ℕ => (5:ℝ)/8) atTop (𝓝 (5/8)) := tendsto_const_nhds
  have hl := h0.sub h
  have hu := h0.add h
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := abs_le.mp (rate_bound hn)
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := abs_le.mp (rate_bound hn)
    linarith

end
end Grid
