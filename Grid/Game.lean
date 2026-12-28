module
public import Grid.Basic

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

abbrev Point := ℤ × ℤ
def rad (p : Point) : ℕ := p.1.natAbs + p.2.natAbs
def Adj (p q : Point) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ p.2 + 1 = q.2)) ∨
  (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ p.1 + 1 = q.1))

/-- Source-centred coordinates, with the nearest side on the left and the
nearer of the perpendicular sides below. -/
structure Board where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d
  square : a + d = b + c

namespace Board
def N (R : Board) := R.a + R.d
def n (R : Board) := R.N + 1
def B (R : Board) : ℤ := R.n * (R.d:ℤ) - R.b * ((R.c:ℤ)+1)
def sites (R : Board) : Finset Point := Icc (-(R.a:ℤ)) R.d ×ˢ Icc (-(R.b:ℤ)) R.c
@[simp] lemma inside {R : Board} {p : Point} : p ∈ R.sites ↔
    (-(R.a:ℤ) ≤ p.1 ∧ p.1 ≤ R.d) ∧ (-(R.b:ℤ) ≤ p.2 ∧ p.2 ≤ R.c) := by
  simp [sites]

lemma size (R : Board) : count R.sites = (R.n:ℤ)^2 := by
  simp only [sites, count, card_product, Int.card_Icc, Nat.cast_mul, n, N]
  have := R.square
  rw [pow_two]
  congr 1 <;> omega
end Board

abbrev Plan := Point → ℕ
def Protected (p : Plan) (t : ℕ) (v : Point) : Prop := 0 < p v ∧ p v ≤ t

/-- State immediately after spread number t. A time stamp of zero means no defence. -/
def Burns (S : Point → Prop) (p : Plan) : ℕ → Point → Prop
  | 0, v => v = (0,0)
  | t+1, v => Burns S p t v ∨
      (S v ∧ ¬ Protected p (t+1) v ∧ ∃ u, Adj u v ∧ Burns S p t u)

def fire (R : Board) (p : Plan) := Burns (· ∈ R.sites) p

structure Legal (R : Board) (p : Plan) : Prop where
  inside : ∀ v, 0 < p v → v ∈ R.sites
  one : ∀ u v, 0 < p u → p u = p v → u = v
  timely : ∀ v, 0 < p v → ¬ fire R p (p v - 1) v

def saved (R : Board) (p : Plan) : Finset Point :=
  R.sites.filter fun v => ∀ t, ¬ fire R p t v

lemma speed {S : Point → Prop} {p : Plan} {t : ℕ} {v : Point}
    (h : Burns S p t v) : rad v ≤ t := by
  induction t generalizing v with
  | zero => simp [Burns] at h; simp [h, rad]
  | succ t ih =>
    rw [Burns] at h
    rcases h with h | ⟨_,_,u,hu,h⟩
    · exact Nat.le_succ_of_le (ih h)
    · have := ih h
      unfold rad at *
      unfold Adj at hu
      omega

lemma persists {S : Point → Prop} {p : Plan} {s t : ℕ} {v : Point}
    (h : Burns S p s v) (hle : s ≤ t) : Burns S p t v := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [Burns]; exact Or.inl ih

lemma idle (R : Board) : Legal R (fun _ => 0) :=
  ⟨by simp, by simp, by simp⟩

def outcomes (R : Board) : Finset ℕ :=
  (range (R.sites.card + 1)).filter fun k => ∃ p, Legal R p ∧ (saved R p).card = k

lemma outcome_mem {R : Board} {p : Plan} (h : Legal R p) :
    (saved R p).card ∈ outcomes R :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)),p,h,rfl⟩

def optimum (R : Board) : ℤ :=
  (outcomes R).max' ⟨_,outcome_mem (idle R)⟩

lemma attained (R : Board) : ∃ p, Legal R p ∧ optimum R = count (saved R p) := by
  obtain ⟨p,hp,he⟩ := (mem_filter.mp (max'_mem (outcomes R) ⟨_,outcome_mem (idle R)⟩)).2
  exact ⟨p,hp,congrArg Nat.cast he.symm⟩

lemma le_optimum {R : Board} {p : Plan} (h : Legal R p) :
    count (saved R p) ≤ optimum R := Int.ofNat_le.mpr (le_max' _ _ (outcome_mem h))

abbrev Source (n : ℕ) := Fin n × Fin n
def fold (n i : ℕ) := min i (n-1-i)
theorem sourceBoard_ok {n : ℕ} (o : Source n) :
    let a := min (fold n o.1) (fold n o.2)
    let b := max (fold n o.1) (fold n o.2)
    a ≤ b ∧ b ≤ n - 1 - b ∧ n - 1 - b ≤ n - 1 - a ∧ a + (n - 1 - a) = b + (n - 1 - b) := by
  unfold fold; exact ⟨by omega, by omega, by omega, by omega⟩

def sourceBoard {n : ℕ} (o : Source n) : Board :=
  let a := min (fold n o.1) (fold n o.2)
  let b := max (fold n o.1) (fold n o.2)
  let h := sourceBoard_ok o
  { a, b, c := n-1-b, d := n-1-a, ab := h.1, bc := h.2.1, cd := h.2.2.1, square := h.2.2.2 }

@[simp] lemma source_n {n : ℕ} (o : Source n) : (sourceBoard o).n = n := by
  simp only [Board.n, Board.N, sourceBoard, fold]
  omega

end
end Grid

