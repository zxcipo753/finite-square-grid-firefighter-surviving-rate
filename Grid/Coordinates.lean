module
public import Grid.Geometry

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {n : ℕ}

/-- Source labels before translation and reflection. -/
def label (v : Source n) : Point := (v.1.val,v.2.val)
def shift (u v : Fin n) : ℤ :=
  if 2*u.val ≤ n-1 then (v.val:ℤ)-u.val else (u.val:ℤ)-v.val

def center (o v : Source n) : Point :=
  if fold n o.1 ≤ fold n o.2 then (shift o.1 v.1,shift o.2 v.2)
  else (shift o.2 v.2,shift o.1 v.1)

lemma center_edges (o v w : Source n) :
    Adj (label v) (label w) ↔ Adj (center o v) (center o w) := by
  simp only [Adj,label,center,shift]
  split_ifs <;> omega

lemma center_injective (o : Source n) : Function.Injective (center o) := by
  intro v w h
  simp only [center,shift,Prod.ext_iff] at h
  apply Prod.ext <;> apply Fin.ext <;> split_ifs at h <;> omega

lemma center_inside (o v : Source n) : center o v ∈ (sourceBoard o).sites := by
  rw [Board.inside]
  have h : ∀ u w : Fin n, -(fold n u:ℤ) ≤ shift u w ∧
      shift u w ≤ (↑(n-1-fold n u):ℤ) := by
    intro u w
    unfold shift fold
    split <;> omega
  have := h o.1 v.1
  have := h o.2 v.2
  unfold center
  split <;> simp only [sourceBoard] <;> omega

/-- The normalization is a vertex bijection preserving and reflecting all grid edges. -/
theorem coordinate_change (o : Source n) :
    center o o = (0,0) ∧ Function.Injective (center o) ∧
    univ.image (center o) = (sourceBoard o).sites ∧
    ∀ v w, Adj (label v) (label w) ↔ Adj (center o v) (center o w) := by
  refine ⟨?_,center_injective o,?_,center_edges o⟩
  · simp [center,shift]
  · apply eq_of_subset_of_card_le (image_subset_iff.mpr fun v _ => center_inside o v)
    rw [card_image_of_injective _ (center_injective o),card_univ]
    have h := Board.size (sourceBoard o)
    rw [source_n,count,pow_two] at h
    simp only [Source,Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (Int.ofNat_inj.mp (h.trans (Nat.cast_mul (α:=ℤ) n n).symm))

end
end Grid
