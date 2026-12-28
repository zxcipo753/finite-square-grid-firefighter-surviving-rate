module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical

def count {α : Type} (s : Finset α) : ℤ := s.card

@[simp] lemma count_range (n : ℕ) : count (range n) = n := by simp [count]
lemma count_nn {α : Type} (s : Finset α) : 0 ≤ count s := by simp [count]
lemma count_le {α : Type} {s t : Finset α} (h : s ⊆ t) : count s ≤ count t :=
  Int.ofNat_le.mpr (card_le_card h)
lemma count_sum {α : Type} (s : Finset α) : count s = ∑ _i ∈ s, (1:ℤ) := by simp [count]
lemma count_split {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    count (s.filter p) + count (s.filter fun i => ¬ p i) = count s := by
  simp [count, ← Nat.cast_add, card_filter_add_card_filter_not]
lemma sum_inject {α β : Type} {s : Finset α} {t : Finset β}
    {f : α → β} {a : α → ℤ} {b : β → ℤ}
    (hf : ∀ i ∈ s, f i ∈ t) (hi : Set.InjOn f s)
    (ha : ∀ i ∈ s, a i ≤ b (f i)) (hb : ∀ i ∈ t, 0 ≤ b i) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ t, b i := by
  calc
    _ ≤ ∑ i ∈ s, b (f i) := sum_le_sum ha
    _ = ∑ i ∈ s.image f, b i := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (fun i h _ => hb i h)

lemma twice_sum (n : ℕ) : 2 * (∑ i ∈ range n, (i:ℤ)) = n * ((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring
end
end Grid
