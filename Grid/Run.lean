module
public import Grid.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def bit (P : Prop) : ℤ := if P then 1 else 0
@[simp] lemma bit_yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
@[simp] lemma bit_no {P : Prop} (h : ¬ P) : bit P = 0 := by simp [bit,h]
lemma bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> omega

theorem firstGap_exists (s : ℕ → Prop) (t : ℕ) : ∃ j, t < j ∨ ¬s j := ⟨t+1, Or.inl (by omega)⟩

def firstGap (s : ℕ → Prop) (t : ℕ) : ℕ :=
  Nat.find (firstGap_exists s t)

lemma gap_spec (s : ℕ → Prop) (t : ℕ) :
    t < firstGap s t ∨ ¬ s (firstGap s t) := by unfold firstGap; exact Nat.find_spec (p:=fun j => t < j ∨ ¬ s j) _
lemma before_gap {s : ℕ → Prop} {t i : ℕ} (h : i < firstGap s t) :
    i ≤ t ∧ s i := by
  have hh : ¬ (t < i ∨ ¬ s i) := Nat.find_min _ h
  exact ⟨by omega, by_contra fun hn => hh (Or.inr hn)⟩

lemma gap_le {s : ℕ → Prop} {t i : ℕ} (h : ¬ s i) : firstGap s t ≤ i :=
  le_of_not_gt fun hi => h (before_gap hi).2

def body (s : ℕ → Prop) (t : ℕ) := (Ico 1 t).filter s
def inherited (s : ℕ → Prop) (t : ℕ) :=
  (range t).filter fun j => s j ∧ s (j+1)
def starts (s : ℕ → Prop) (t : ℕ) :=
  (Ico 1 t).filter fun j => s j ∧ ¬ s (j+1) ∧ firstGap s t < j

lemma body_bounds {s : ℕ → Prop} {t l r : ℕ}
    (hl : firstGap s t = l) (hr : firstGap (fun j => s (t-j)) t = r)
    (hg : l ≤ t) :
    l + r ≤ t ∧ (l-1:ℕ) + (r-1:ℕ) ≤ (body s t).card ∧
    ((starts s t).card = 0 ↔ (body s t).card = (l-1:ℕ) + (r-1:ℕ)) := by
  have gl : ¬s l := by have := gap_spec s t; rw [hl] at this; exact this.resolve_left (by omega)
  have hrr : r ≤ t-l := by
    rw [← hr]; exact gap_le (by rwa [Nat.sub_sub_self hg])
  let attached := Ico 1 l ∪ Ico (t-r+1) t
  have sub : attached ⊆ body s t := by
    intro j hj
    simp only [attached,mem_union,mem_Ico] at hj
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩
    rcases hj with hj|hj
    · exact (before_gap (show j < firstGap s t by omega)).2
    · have hh := (before_gap (show t-j < firstGap (fun j => s (t-j)) t by omega)).2
      rwa [Nat.sub_sub_self (by omega : j ≤ t)] at hh
  have size : attached.card = (l-1:ℕ) + (r-1:ℕ) := by
    unfold attached
    rw [card_union_of_disjoint, Nat.card_Ico,Nat.card_Ico]
    · omega
    · rw [disjoint_left]; simp only [mem_Ico]; intros; omega
  refine ⟨by omega,by rw [← size]; exact card_le_card sub,?_⟩
  rw [← size]
  constructor
  · intro hz
    suffices body s t = attached by rw [this]
    apply Subset.antisymm _ sub
    intro j hj
    obtain ⟨hj,hs⟩ := mem_filter.mp hj
    rw [mem_Ico] at hj
    simp only [attached,mem_union,mem_Ico]
    by_cases h : j < l
    · exact Or.inl ⟨hj.1,h⟩
    right
    have hlj : l < j := by by_contra! hc; exact gl (by rwa [show l=j by omega])
    have hall : ∀ i, j ≤ i → i ≤ t → s i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => hs
      | succ i hi ih =>
        intro h
        by_contra hn
        have hmem : i ∈ starts s t := mem_filter.mpr
          ⟨mem_Ico.mpr (by omega),ih (by omega),hn,by omega⟩
        have := card_pos.mpr ⟨_,hmem⟩
        omega
    have gr := gap_spec (fun i => s (t-i)) t
    rw [hr] at gr
    by_contra hn
    exact (gr.resolve_left (by omega)) (hall _ (by omega) (by omega))
  · intro he
    have eq := eq_of_subset_of_card_le sub he.le
    by_contra hn
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hj,hs,hc,hlj⟩ := mem_filter.mp hj
    have ha : j ∈ attached := eq.symm ▸ (show j ∈ body s t from mem_filter.mpr ⟨hj,hs⟩)
    simp only [attached,mem_union,mem_Ico] at ha
    rw [mem_Ico] at hj
    have hh := (before_gap (show t-(j+1) < firstGap (fun j => s (t-j)) t by omega)).2
    rw [Nat.sub_sub_self (by omega : j+1 ≤ t)] at hh
    exact hc hh

lemma edge_count {s : ℕ → Prop} {t : ℕ} (hg : firstGap s t ≤ t) :
    count (inherited s t) + count (starts s t) = count (body s t) := by
  let sh := (range t).filter s
  let ends := sh.filter fun i => ¬ s (i+1)
  have he : count (inherited s t) + count ends = count sh := by
    rw [show inherited s t = sh.filter (fun j => s (j+1)) by
      unfold sh inherited; rw [filter_filter]]
    exact count_split sh _
  by_cases h : s 0
  · have hp : 0 < firstGap s t := by
      have := gap_spec s t
      by_contra! hn
      rw [show firstGap s t = 0 by omega] at this
      exact (this.resolve_left (by omega)) h
    have ht : sh = insert 0 (body s t) := by
      ext i
      simp only [sh,body,mem_filter,mem_range,mem_insert,mem_Ico]
      by_cases hi : i = 0
      · subst i; simp [h,show 0<t by omega]
      · simp [hi,show 1 ≤ i by omega]
    let j := firstGap s t - 1
    have hj : j+1 = firstGap s t := by unfold j; omega
    have hj' : s j := (before_gap (show j < firstGap s t by omega)).2
    have hn : ¬s (j+1) := hj.symm ▸ (gap_spec s t).resolve_left (by omega)
    have hs : ends = insert j (starts s t) := by
      ext i
      simp only [ends,sh,starts,mem_filter,mem_range,mem_insert,mem_Ico]
      constructor
      · rintro ⟨⟨hi,hsi⟩,hni⟩
        have := gap_le (t:=t) hni
        have hne : i ≠ j+1 := by rintro rfl; contradiction
        by_cases e : i=j
        · exact .inl e
        · exact .inr ⟨by omega,hsi,hni,by omega⟩
      · rintro (rfl|⟨hi,hsi,hni,_⟩)
        · exact ⟨⟨by omega,hj'⟩,hn⟩
        · exact ⟨⟨hi.2,hsi⟩,hni⟩
    have hnj : j ∉ starts s t := fun h' => by have := (mem_filter.mp h').2.2.2; omega
    have hn0 : 0 ∉ body s t := by simp [body]
    unfold count at *
    rw [hs,ht,card_insert_of_notMem hnj,card_insert_of_notMem hn0] at he
    omega
  · have ht : sh = body s t := by
      ext i
      simp only [sh,body,mem_filter,mem_range,mem_Ico]
      by_cases hi : i = 0
      · subst i; simp [h]
      · simp [show 1 ≤ i by omega]
    have hs : ends = starts s t := by
      ext i
      simp only [ends,ht,body,starts,mem_filter,mem_Ico]
      have := gap_le (t:=t) h
      exact ⟨fun ⟨⟨hi,hsi⟩,hn⟩ => ⟨hi,hsi,hn,by omega⟩,fun ⟨hi,hsi,hn,_⟩ => ⟨⟨hi,hsi⟩,hn⟩⟩
    rwa [ht,hs] at he

end
end Grid
