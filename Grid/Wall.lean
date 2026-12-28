module
public import Grid.Game

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def offset (R : Board) (y : ℤ) : ℕ := min y.natAbs R.b

def wallTime (R : Board) (y : ℤ) : ℕ :=
  if y < 0 then 2*y.natAbs else 1 + offset R y + y.natAbs

def wall (R : Board) (v : Point) : ℕ :=
  if v ∈ R.sites ∧ v.1 = (offset R v.2 : ℤ) + 1 then wallTime R v.2 else 0

lemma wall_legal (R : Board) : Legal R (wall R) := by
  constructor
  · intro v h
    unfold wall at h
    split at h
    · exact ‹_ ∧ _›.1
    · omega
  · rintro ⟨x,y⟩ ⟨z,w⟩ h e
    simp only [wall, Board.inside, wallTime, offset] at h e
    apply Prod.ext <;> dsimp <;> split_ifs at * <;> omega
  · intro v h f
    have hh := speed f
    unfold wall at h hh
    split at *
    · rename_i ht
      simp only [ht] at hh
      simp only [Board.inside, offset] at ht
      simp only [wallTime, offset, rad] at hh h
      split_ifs at * <;> omega
    · omega

lemma wall_blocks (R : Board) (t : ℕ) (v : Point) (hf : fire R (wall R) t v) :
    v.1 ≤ (offset R v.2 : ℤ) := by
  unfold fire at hf
  induction t generalizing v with
  | zero => simp [Burns] at hf; simp [hf]
  | succ t ih =>
    rw [Burns] at hf
    rcases hf with h|⟨hv,hp,u,hu,fu⟩
    · exact ih v h
    have hs := speed fu
    have hh := ih u fu
    by_contra! hn
    have he : v.1 = (offset R v.2 : ℤ) + 1 := by
      unfold Adj at hu
      unfold offset at *
      omega
    apply hp
    simp only [Protected, wall, hv, he, and_self, ↓reduceIte, wallTime]
    simp only [Board.inside] at hv
    unfold Adj at hu
    unfold rad at hs
    unfold offset at *
    split <;> omega

lemma row_cost (R : Board) :
    ∑ i ∈ range R.n, (offset R ((i:ℤ)-R.b) : ℤ) = R.b * ((R.c:ℤ)+1) := by
  have he : R.n = R.b + R.b + (R.c+1-R.b) := by
    unfold Board.n Board.N
    have := R.square
    have := R.bc
    omega
  rw [he, sum_range_add, sum_range_add]
  have h₁ : ∑ i ∈ range R.b, (offset R ((i:ℤ)-R.b) : ℤ) =
      ∑ i ∈ range R.b, ((R.b:ℤ)-i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold offset
    omega
  have h₂ : ∑ i ∈ range R.b, (offset R ((↑(R.b+i):ℤ)-R.b) : ℤ) =
      ∑ i ∈ range R.b, (i:ℤ) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold offset
    omega
  have h₃ : ∑ i ∈ range (R.c+1-R.b), (offset R ((↑(R.b+R.b+i):ℤ)-R.b) : ℤ) =
      ∑ _i ∈ range (R.c+1-R.b), (R.b:ℤ) := by
    apply sum_congr rfl
    intro i _
    unfold offset
    omega
  rw [h₁,h₂,h₃,sum_sub_distrib,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub (by have := R.bc; omega),Nat.cast_succ]
  ring

lemma wall_lower (R : Board) : R.B ≤ optimum R := by
  let row (i : ℕ) : Finset Point :=
    (Icc ((offset R ((i:ℤ)-R.b):ℤ)+1) (R.d:ℤ)) ×ˢ {((i:ℤ)-R.b)}
  have hd : (range R.n : Set ℕ).PairwiseDisjoint row := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro v hi hj
    simp only [row,mem_product,mem_singleton] at hi hj
    omega
  have hs : (range R.n).biUnion row ⊆ saved R (wall R) := by
    intro v hv
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hv
    simp only [row,mem_product,mem_Icc,mem_singleton] at hh
    have := R.square
    simp only [mem_range, Board.n, Board.N] at hi
    rw [saved,mem_filter,Board.inside]
    refine ⟨by omega, fun t ht => ?_⟩
    have h := wall_blocks R t v ht
    rw [hh.2] at h
    omega
  refine le_trans ?_ ((count_le hs).trans (le_optimum (wall_legal R)))
  have hrow : ∀ i, count (row i) = (R.d:ℤ)-offset R ((i:ℤ)-R.b) := by
    intro i
    simp only [count,row,card_product,card_singleton,mul_one,Int.card_Icc,offset]
    have := R.bc
    have := R.cd
    omega
  rw [count,card_biUnion hd,Nat.cast_sum]
  change R.B ≤ ∑ i ∈ range R.n, count (row i)
  simp_rw [hrow]
  rw [sum_sub_distrib,row_cost,sum_const,card_range,nsmul_eq_mul]
  exact le_rfl

end
end Grid
