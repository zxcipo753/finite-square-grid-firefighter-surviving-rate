module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-! # One firefighter on the finite square grid -/
@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

/-- Cardinality as a signed integer. -/ def count {α : Type} (s : Finset α) : ℤ := s.card
/-- Lattice vertex. -/ abbrev Point := ℤ × ℤ
/-- Manhattan distance from the source. -/ def rad (p : Point) : ℕ := p.1.natAbs + p.2.natAbs
/-- A unit step in exactly one coordinate. -/
def Adj (p q : Point) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ p.2 + 1 = q.2)) ∨
  (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ p.1 + 1 = q.1))
/-- Ordered side distances after centering, with the nearest side on the left. -/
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
/-- Edge length of a side. -/ def N (R : Board) := R.a + R.d
/-- Vertices per side. -/ def n (R : Board) := R.N + 1
/-- Wall lower bound. -/ def B (R : Board) : ℤ := R.n * (R.d:ℤ) - R.b * ((R.c:ℤ)+1)
/-- Closed board rectangle. -/ def sites (R : Board) : Finset Point := Icc (-(R.a:ℤ)) R.d ×ˢ Icc (-(R.b:ℤ)) R.c
end Board

/-- Protection round per site, with zero for no protection. -/ abbrev Plan := Point → ℕ
/-- Protection in force by t. -/ def Protected (p : Plan) (t : ℕ) (v : Point) : Prop := 0 < p v ∧ p v ≤ t
/-- Fire on region S after t spreads, starting at the origin and protecting before each spread. -/
def Burns (S : Point → Prop) (p : Plan) : ℕ → Point → Prop
  | 0, v => v = (0,0)
  | t+1, v => Burns S p t v ∨
      (S v ∧ ¬ Protected p (t+1) v ∧ ∃ u, Adj u v ∧ Burns S p t u)
/-- Fire restricted to the board. -/ def fire (R : Board) (p : Plan) := Burns (· ∈ R.sites) p
/-- Positive stamps occur on the board, at most once per round and only before ignition. -/
structure Legal (R : Board) (p : Plan) : Prop where
  inside : ∀ v, 0 < p v → v ∈ R.sites
  one : ∀ u v, 0 < p u → p u = p v → u = v
  timely : ∀ v, 0 < p v → ¬ fire R p (p v - 1) v
/-- All board sites that never burn, including protected sites. -/
def saved (R : Board) (p : Plan) : Finset Point :=
  R.sites.filter fun v => ∀ t, ¬ fire R p t v
theorem idle (R : Board) : Legal R (fun _ => 0) := by sorry
/-- Attainable survivor counts, bounded by the number of board sites. -/
def outcomes (R : Board) : Finset ℕ :=
  (range (R.sites.card + 1)).filter fun k => ∃ p, Legal R p ∧ (saved R p).card = k
theorem outcome_mem {R : Board} {p : Plan} (h : Legal R p) :
    (saved R p).card ∈ outcomes R := by sorry
/-- Largest attainable count, with idling witnessing nonemptiness. -/
def optimum (R : Board) : ℤ :=
  (outcomes R).max' ⟨_,outcome_mem (idle R)⟩

/-- Possible ignition sites. -/ abbrev Source (n : ℕ) := Fin n × Fin n
/-- Distance to the nearer endpoint. -/ def fold (n i : ℕ) := min i (n-1-i)
/-- Well-formedness of sorted centered side distances. -/
theorem sourceBoard_ok {n : ℕ} (o : Source n) :
    let a := min (fold n o.1) (fold n o.2)
    let b := max (fold n o.1) (fold n o.2)
    a ≤ b ∧ b ≤ n - 1 - b ∧ n - 1 - b ≤ n - 1 - a ∧ a + (n - 1 - a) = b + (n - 1 - b) := by sorry
/-- Fold the two coordinates, sort them and use the complements for the opposite sides. -/
def sourceBoard {n : ℕ} (o : Source n) : Board :=
  let a := min (fold n o.1) (fold n o.2)
  let b := max (fold n o.1) (fold n o.2)
  let h := sourceBoard_ok o
  { a, b, c := n-1-b, d := n-1-a, ab := h.1, bc := h.2.1, cd := h.2.2.1, square := h.2.2.2 }
/-- Sum of optima over all source vertices. -/ def savedTotal (n : ℕ) := ∑ x : Source n, optimum (sourceBoard x)
/-- Uniform mean of the optimal saved fraction. -/ def rate (n : ℕ) : ℝ := (savedTotal n : ℝ) / (n:ℝ)^4
variable {n : ℕ}
/-- Original integer coordinates. -/ def label (v : Source n) : Point := (v.1.val,v.2.val)
/-- Signed displacement with the nearer endpoint on the nonpositive side. -/
def shift (u v : Fin n) : ℤ :=
  if 2*u.val ≤ n-1 then (v.val:ℤ)-u.val else (u.val:ℤ)-v.val
/-- Translate, reflect and order axes to match the distances in the source board. -/
def center (o v : Source n) : Point :=
  if fold n o.1 ≤ fold n o.2 then (shift o.1 v.1,shift o.2 v.2)
  else (shift o.2 v.2,shift o.1 v.1)

/-- Signs of the two coordinates. -/ abbrev Quad := Bool × Bool
/-- Quadrant and choice of starting axis. -/ abbrev Arm := Quad × Bool
/-- Keep the sign if true, else negate. -/ def sgn (b : Bool) (x : ℤ) := if b then x else -x
/-- Apply the two quadrant signs. -/ def xy (q : Quad) (x y : ℤ) : Point := (sgn q.1 x, sgn q.2 y)
/-- Arm to lattice coordinates. -/ def loc (i : Arm) (x y : ℤ) : Point := if i.2 then xy i.1 y x else xy i.1 x y
/-- Use the other quadrant at the same directed axis. -/
def flip (i : Arm) : Arm :=
  if i.2 then ((!i.1.1,i.1.2),true) else ((i.1.1,!i.1.2),false)
/-- Traverse the same quadrant backwards. -/ def rev (i : Arm) : Arm := (i.1,!i.2)
/-- Site j along a radius-t arc for j ≤ t. -/ def ray (i : Arm) (t j : ℕ) := loc i (↑(t-j)) j
/-- Distance to the side along the arm's starting axis. -/
def D (R : Board) (i : Arm) :=
  if i.2 then (if i.1.2 then R.c else R.b) else (if i.1.1 then R.d else R.a)
/-- Shortfall of D from the longest distance. -/ def eta (R : Board) (i : Arm) : ℤ := (R.d:ℤ) - D R i
/-- The fire on the whole lattice misses this site at its Manhattan distance. -/
def shadow (p : Plan) (v : Point) := ¬ Burns (fun _ => True) p (rad v) v
/-- A neighbour one step closer to the origin is clear. -/
def falling (p : Plan) (v : Point) := ∃ u, Adj u v ∧ rad u + 1 = rad v ∧ ¬shadow p u
/-- A clear parent exists and the site is protected by its radius. -/
def eff (p : Plan) (v : Point) := falling p v ∧ Protected p (rad v) v

/-- Integer indicator. -/ def bit (P : Prop) : ℤ := if P then 1 else 0
/-- Witness that some index clears or escapes radius t. -/
theorem firstGap_exists (s : ℕ → Prop) (t : ℕ) : ∃ j, t < j ∨ ¬s j := by sorry
/-- First failed test from 0 through t, or t+1 if all pass. -/
def firstGap (s : ℕ → Prop) (t : ℕ) : ℕ :=
  Nat.find (firstGap_exists s t)
/-- Ends of detached shadow intervals, indexed by the site before a clear successor. -/
def starts (s : ℕ → Prop) (t : ℕ) :=
  (Ico 1 t).filter fun j => s j ∧ ¬ s (j+1) ∧ firstGap s t < j
/-- Sites within radius t satisfying f. -/
def ball (t : ℕ) (f : Point → Prop) :=
  ((Icc (-(t:ℤ)) t) ×ˢ (Icc (-(t:ℤ)) t)).filter fun v => rad v ≤ t ∧ f v
/-- Radius-t sites satisfying f. -/ def shell (t : ℕ) (f : Point → Prop) := (ball t f).filter fun v => rad v = t
/-- Axis site indexed by sign and horizontal or vertical axis. -/
def axisPt (q : Quad) (t : ℕ) : Point :=
  if q.2 then (sgn q.1 t,0) else (0,sgn q.1 t)
/-- Test f along a diamond arc. -/ def seqAt (f : Point → Prop) (i : Arm) (t j : ℕ) := f (ray i t j)
/-- Length of the shadow prefix. -/ def P (p : Plan) (i : Arm) (t : ℕ) := firstGap (seqAt (shadow p) i t) t
/-- Rooted rows below the axis. -/ def qLen (p : Plan) (i : Arm) (t : ℕ) := P p (flip i) t - 1
/-- Detached run ends in a quadrant. -/
def lost (p : Plan) (q : Quad) (t : ℕ) :=
  starts (seqAt (shadow p) (q,false) t) t
/-- Detached runs on the full diamond. -/ def m (p : Plan) (t : ℕ) := ∑ q, count (lost p q t)
/-- Earlier layers with a detached run. -/ def K (p : Plan) (t : ℕ) := ∑ j ∈ range t, bit (0 < m p j)
/-- Earlier detached runs past one per layer. -/ def W (p : Plan) (t : ℕ) := ∑ j ∈ range t, max (m p j - 1) 0
/-- t minus effective moves of radius ≤ t. -/ def Q (p : Plan) (t : ℕ) : ℤ := t - count (ball t (eff p))
/-- Full diamond shadow size. -/ def total (p : Plan) (t : ℕ) := count (shell t (shadow p))
/-- Indicator of a shadowed axis site. -/ def ax (p : Plan) (q : Quad) (t : ℕ) := bit (shadow p (axisPt q t))
/-- Interior sites in the two rooted prefixes of a quadrant, omitting the axes. -/
def attached (p : Plan) (q : Quad) (t : ℕ) : ℤ :=
  ↑(P p (q,false) t - 1) + (↑(P p (q,true) t - 1) : ℤ)
/-- Sites in rooted runs. -/ def A (p : Plan) (t : ℕ) := (∑ q, attached p q t) + ∑ q, ax p q t
/-- Shadowed sites in detached runs. -/ def f (p : Plan) (t : ℕ) := total p t - A p t

/-- Shadow on the finite board. -/ def onBoard (R : Board) (p : Plan) (v : Point) := shadow p v ∧ v ∈ R.sites
/-- Layer comparison count. -/ def b (R : Board) (t : ℕ) : ℤ := t - 2 * max ((t:ℤ)-R.d) 0
/-- Board shadow size on the layer minus its comparison count. -/
def excess (R : Board) (p : Plan) (t : ℕ) : ℤ := count (shell t (onBoard R p)) - b R t
/-- The arm has a site on the board. -/
def visible (R : Board) (p : Plan) (t : ℕ) (i : Arm) :=
  ∃ j < P p i t, ray i t j ∈ R.sites
/-- Rooted sites outside this arm plus K and the side shortfall. -/
def Zarm (R : Board) (p : Plan) (t : ℕ) (i : Arm) :=
  A p t - P p i t + K p t + eta R i
/-- Minimum of the eight arm values. -/
def Z (R : Board) (p : Plan) (t : ℕ) :=
  (univ.image (Zarm R p t)).min' (univ_nonempty.image _)
/-- Both transition inequalities on the layer, with the first tested for every arm. -/
def Good (R : Board) (p : Plan) (t : ℕ) :=
  (∀ i, (t:ℤ)-R.d ≤ Zarm R p t i) ∧ 2*((t:ℤ)-R.d) ≤ A p t + K p t
/-- Protections through T other than effective moves of radius at most N. -/
def spent (R : Board) (p : Plan) (T : ℕ) :=
  R.sites.filter fun v => Protected p T v ∧ v ∉ ball R.N (eff p)
/-- Number of spent protections. -/ def L (R : Board) (p : Plan) (T : ℕ) := count (spent R p T)
/-- Remaining budget after K and A at T. -/ def H (p : Plan) (T : ℕ) : ℤ := T - K p T - A p T
/-- Layer charge Q plus W. -/ def cost (p : Plan) (t : ℕ) := Q p t + W p t
/-- Sum of charges from 1 through T. -/ def C (p : Plan) (T : ℕ) := ∑ i ∈ range T, cost p (i+1)
/-- Deficit at r with K fixed at T. -/ def deficit (A : ℕ → ℤ) (K : ℤ) (r : ℕ) : ℤ := max ((r:ℤ) - A r - K) 0

/-- Positive columns with effective protection in local row −k at radius at most T. -/
def marksAt (p : Plan) (i : Arm) (T k : ℕ) :=
  (Icc 1 T).filter fun z : ℕ => eff p (loc (flip i) z k) ∧ z+k ≤ T
/-- Rightmost candidate mark in that row, or zero if none exists. -/
def mark (p : Plan) (i : Arm) (T k : ℕ) :=
  if h : (marksAt p i T k).Nonempty then (marksAt p i T k).max' h else 0
/-- Signed column in local arm coordinates. -/
def xSigned (i : Arm) (v : Point) : ℤ :=
  if i.2 then sgn i.1.2 v.2 else sgn i.1.1 v.1
/-- Columns excluded by marks or spent protections, truncated to nonnegative indices. -/
def blocked (R : Board) (p : Plan) (i : Arm) (T : ℕ) :=
  (Icc 1 (qLen p i T)).image (mark p i T) ∪ (spent R p T).image (fun v => (xSigned i v).toNat)
/-- Columns strictly between the axis and side that remain after deletion. -/
def free (R : Board) (p : Plan) (i : Arm) (T : ℕ) :=
  Ico 1 (D R i) \ blocked R p i T
/-- Elements strictly to the right. -/ def after (s : Finset ℕ) (x : ℕ) := (s.filter (fun z => x < z)).card
/-- Target height at zero-based index j. -/ def height (J j : ℕ) := min (j+1) (J-1-j)
/-- First failed arm test below h, or h when no test fails. -/
def tested (p : Plan) (i : Arm) (x h : ℕ) :=
  min h (firstGap (fun y => y < P p i (x+y-1)) h)
/-- Shadowed board sites of radius at most N burning by T. -/
def returned (R : Board) (p : Plan) (T : ℕ) :=
  ball R.N (fun v => onBoard R p v ∧ fire R p T v)
/-- Shadowed board sites of radius at most N that ever burn, counted without a time cutoff. -/
def X (R : Board) (p : Plan) :=
  count (ball R.N (fun v => onBoard R p v ∧ ∃ t, fire R p t v))

/-- Theorem 1. Bounds for the optimum after the source is known. -/
theorem pointwise {n : ℕ} (_hn : 2 ≤ n) (o : Source n) :
    let R := sourceBoard o
    (n:ℤ)*R.d-R.b*((R.c:ℤ)+1) ≤ optimum R ∧
      optimum R ≤ (n:ℤ)*R.d-R.b*((R.c:ℤ)+1)+5*((n:ℤ)-1) := by sorry
/-- Corollary 2. Finite error for the uniform mean. -/
theorem rate_bound {n : ℕ} (hn : 2 ≤ n) : |rate n - 5/8| ≤ 7/(n:ℝ) := by sorry
open Filter Topology in
/-- Corollary 2. Convergence along all natural grid sizes. -/
theorem rate_limit : Tendsto rate atTop (𝓝 (5/8)) := by sorry

variable {R : Board} {p : Plan} {T t : ℕ}
/-- Lemma 3. Clear gaps, disjoint prefixes and the full shadow identity. -/
theorem lemma3 (hp : Legal R p) (t : ℕ) :
    (∀ i, ∃ j ≤ t, ¬shadow p (ray i t j)) ∧
    (∀ i, P p i t + P p (rev i) t ≤ t) ∧
    A p t + f p t = (t:ℤ)-Q p t-K p t-W p t ∧ 0 ≤ f p t ∧ (m p t = 0 ↔ f p t = 0) := by sorry
/-- Lemma 4. Clipping according to visibility and the resulting detached run requirements. -/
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
        (1 < excess R p t → 2 ≤ m p t))) := by sorry
/-- Lemma 5. The late-layer bound multiplied by four. -/
theorem late (hp : Legal R p) (hd : R.d ≤ T) (ht : T ≤ R.N) (hg : Good R p T) :
    let w := R.N-T
    4 * ∑ j ∈ range w, excess R p (T+(j+1)) ≤
      8*(w:ℤ) + max ((w:ℤ)-L R p T) 0 ^ 2 + H p T ^ 2 := by sorry
/-- Lemma 6. Rank and its two consequences for any cutoff T. -/
theorem rank (hp : Legal R p) (T : ℕ) :
    (∑ r ∈ range T, deficit (A p) (K p T) r) ≤ C p T ∧
    H p T*(H p T-1) ≤ 2*C p T ∧
    H p T^2-2*H p T ≤ 4*∑ r ∈ range T,
      max (deficit (A p) (K p T) r - ((T:ℤ)-r)) 0 := by sorry
/-- Lemma 7. Return counts at first failure, with paper index j+1 for Lean index j. -/
theorem lemma7 (hp : Legal R p) (hd : R.d ≤ T) (ht : T < R.N) (i : Arm)
    (he : Zarm R p T i = T-(R.d:ℤ))
    (J : ℕ) (hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1)
    (x : ℕ → ℕ) (hx : ∀ j < J, x j ∈ free R p i T ∧ x j + (J-j) ≤ D R i)
    (hi : ∀ j k, j < k → k < J → x j < x k) :
    let y := fun j => tested p i (x j) (height J j)
    (∀ j < J, (y j:ℤ) ≤ count ((returned R p T).filter fun v => xSigned i v = (x j : ℤ))) ∧
    ∑ j ∈ range J, (y j:ℤ) ≤ X R p := by sorry

-- Supporting results for the game, the return paths and the discrete average.
theorem coordinate_change (o : Source n) :
    center o o = (0,0) ∧ Function.Injective (center o) ∧
    univ.image (center o) = (sourceBoard o).sites ∧
    ∀ v w, Adj (label v) (label w) ↔ Adj (center o v) (center o w) := by sorry
theorem earliest {v : Point} (hv : v ∈ R.sites) :
    ¬shadow p v ↔ fire R p (rad v) v := by sorry
theorem wall_lower (R : Board) : R.B ≤ optimum R := by sorry
theorem upper (hp : Legal R p) : count (saved R p) ≤ R.B + 5*R.N := by sorry
theorem pointwise_board (R : Board) :
    R.B ≤ optimum R ∧ optimum R ≤ R.B + 5*R.N := by sorry
theorem attained (R : Board) : ∃ p, Legal R p ∧ optimum R = count (saved R p) := by sorry

theorem transition (hp : Legal R p) :
    ∃ T, R.d ≤ T ∧ T ≤ R.N ∧ (∀ t ≤ T, Good R p t) ∧ (T < R.N → ¬Good R p (T+1)) := by sorry
variable {i : Arm} {J : ℕ}
theorem select_columns (hp : Legal R p)
    (he : Zarm R p T i = T-(R.d:ℤ))
    (hj : (J:ℤ) = R.N - (T:ℤ) - L R p T - 1) :
    ∃ x : ℕ → ℕ, (∀ j < J, x j ∈ free R p i T ∧
      after (free R p i T) (x j) = J-1-j ∧ x j + (J-j) ≤ D R i) ∧
      (∀ j k, j < k → k < J → x j < x k) := by sorry
theorem target (hp : Legal R p) (hd : R.d ≤ T) (ht : T < R.N)
    (hg : Good R p T) (hf : ¬Good R p (T+1)) :
    let w := R.N-T
    max ((w:ℤ)-L R p T) 0 ^ 2 + H p T ^ 2 ≤ 4*(X R p + C p T) + 8*R.N := by sorry
theorem burn (hp : Legal R p) (ht : T ≤ R.N) (i : Arm) (J : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ j < J, x j ∈ free R p i T)
    (hi : Set.InjOn x (range J))
    (ha : qLen p i T+1 ≤ R.a)
    (hy : ∀ j < J, y j ≤ R.a)
    (htime : ∀ j < J, x j + qLen p i T + 1 + y j ≤ T)
    (hpass : ∀ j < J, ∀ z < y j, z < P p i (x j+z-1)) :
    ∑ j ∈ range J, (y j:ℤ) ≤ X R p := by sorry
variable {x y : ℕ}
theorem burn_column (hp : Legal R p) (ht : T ≤ R.N) (hx : x ∈ free R p i T)
    (ha : qLen p i T+1 ≤ R.a) (hy : y ≤ R.a)
    (htime : x + qLen p i T + 1 + y ≤ T)
    (hpass : ∀ j < y, j < P p i (x+j-1)) :
    (y:ℤ) ≤ count ((returned R p T).filter fun v => xSigned i v = (x : ℤ)) := by sorry
theorem base_average {n : ℕ} (hn : 2 ≤ n) :
    let s := ∑ x : Source n, (sourceBoard x).B
    5*(n:ℤ)^4-16*(n:ℤ)^3 ≤ 8*s ∧ 8*s ≤ 5*(n:ℤ)^4 := by sorry

end
end Grid
