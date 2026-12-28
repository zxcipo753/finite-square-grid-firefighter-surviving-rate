module
public import Grid.Game
public import Grid.Run
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

abbrev Quad := Bool × Bool
abbrev Arm := Quad × Bool
def sgn (b : Bool) (x : ℤ) := if b then x else -x
def xy (q : Quad) (x y : ℤ) : Point := (sgn q.1 x, sgn q.2 y)
def loc (i : Arm) (x y : ℤ) : Point := if i.2 then xy i.1 y x else xy i.1 x y
def flip (i : Arm) : Arm :=
  if i.2 then ((!i.1.1,i.1.2),true) else ((i.1.1,!i.1.2),false)
def rev (i : Arm) : Arm := (i.1,!i.2)
def ray (i : Arm) (t j : ℕ) := loc i (↑(t-j)) j
def D (R : Board) (i : Arm) :=
  if i.2 then (if i.1.2 then R.c else R.b) else (if i.1.1 then R.d else R.a)
def eta (R : Board) (i : Arm) : ℤ := (R.d:ℤ) - D R i

lemma loc_inj {i : Arm} {x y a b : ℤ} (h : loc i x y = loc i a b) :
    x = a ∧ y = b := by
  simp only [loc,xy,sgn] at h
  split_ifs at h <;> simp_all

lemma loc_rad (i : Arm) (x y : ℤ) : rad (loc i x y) = x.natAbs+y.natAbs := by
  simp only [loc,xy,sgn,rad]
  split_ifs <;> simp [add_comm]

@[simp] lemma ray_rad {t j : ℕ} (i : Arm) (h : j ≤ t) : rad (ray i t j) = t := by
  rw [ray,loc_rad]; omega

lemma loc_adj (i : Arm) (x y : ℤ) : Adj (loc i x y) (loc i x (y+1)) := by
  simp only [loc,xy,sgn,Adj]
  split_ifs <;> omega

lemma flip_loc (i : Arm) (x y : ℤ) : loc (flip i) x y = loc i x (-y) := by
  rcases i with ⟨⟨u,v⟩,w⟩
  cases w <;> simp [flip,loc,xy,sgn] <;> split_ifs <;> simp_all

lemma flip_flip (i : Arm) : flip (flip i) = i := by
  rcases i with ⟨⟨u,v⟩,w⟩
  cases w <;> simp [flip]
lemma flip_quad (i : Arm) : (flip i).1 ≠ i.1 := by
  rcases i with ⟨⟨u,v⟩,w⟩
  cases w <;> simp [flip]
lemma rev_loc (i : Arm) (x y : ℤ) : loc (rev i) x y = loc i y x := by
  obtain ⟨q,b⟩ := i; cases b <;> rfl
lemma rev_ray (i : Arm) {t j : ℕ} (h : j ≤ t) : ray (rev i) t j = ray i t (t-j) := by
  rw [ray,ray,rev_loc,Nat.sub_sub_self h]

lemma dims (R : Board) (i : Arm) :
    R.a ≤ D R i ∧ D R i ≤ R.d ∧ D R i + D R (rev i) ≤ R.c + R.d ∧ 0 ≤ eta R i := by
  have := R.ab
  have := R.bc
  have := R.cd
  obtain ⟨q,b⟩ := i
  cases b <;> simp [eta,D,rev] <;> split_ifs <;> omega

lemma loc_board {R : Board} {i : Arm} {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    loc i x y ∈ R.sites ↔ x ≤ D R i ∧ y ≤ D R (rev i) := by
  obtain ⟨q,b⟩ := i
  cases b <;> simp [D,rev,loc,xy,sgn] <;> split_ifs <;> omega

def shadow (p : Plan) (v : Point) := ¬ Burns (fun _ => True) p (rad v) v
def falling (p : Plan) (v : Point) := ∃ u, Adj u v ∧ rad u + 1 = rad v ∧ ¬shadow p u
def eff (p : Plan) (v : Point) := falling p v ∧ Protected p (rad v) v

@[simp] lemma origin (p : Plan) : ¬shadow p (0,0) := by simp [shadow,rad,Burns]

lemma shadow_rule {p : Plan} {v : Point} (hv : 0 < rad v) :
    shadow p v ↔ ¬falling p v ∨ eff p v := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hh : falling p v ↔ ∃ u, Adj u v ∧ Burns (fun _ => True) p t u := by
    simp only [falling,shadow,not_not,ht,Nat.succ_inj]
    constructor
    · rintro ⟨u,hu,hr,h⟩
      exact ⟨u,hu,hr ▸ h⟩
    · rintro ⟨u,hu,h⟩
      have hs := speed h
      have he : rad u = t := by unfold Adj at hu; unfold rad at hs ht ⊢; omega
      exact ⟨u,hu,he,he.symm ▸ h⟩
  have hn : ¬Burns (fun _ => True) p t v := fun h => by have := speed h; omega
  unfold shadow eff
  rw [ht,Burns,← hh]
  tauto

lemma clear_fire {R : Board} {p : Plan} {v : Point} (hv : v ∈ R.sites)
    (hc : ¬shadow p v) : fire R p (rad v) v := by
  unfold shadow at hc
  replace hc := not_not.mp hc
  generalize ht : rad v = t at *
  unfold fire
  induction t generalizing v with
  | zero =>
    simp [Burns] at hc
    simp [Burns,hc]
  | succ t ih =>
    rw [Burns] at hc ⊢
    rcases hc with hc | ⟨_,hp,u,hu,h⟩
    · have := speed hc; omega
    have hs := speed h
    have he : rad u = t := by unfold Adj at hu; unfold rad at hs ht ⊢; omega
    have hi : u ∈ R.sites := by
      rw [Board.inside] at hv ⊢
      unfold Adj at hu; unfold rad at he ht
      omega
    exact .inr ⟨hv,hp,u,hu,ih hi he h⟩

lemma parents (p : Plan) (i : Arm) (x y : ℕ) :
    falling p (loc i x y) ↔
    (0 < x ∧ ¬shadow p (loc i (↑(x-1)) y)) ∨
    (0 < y ∧ ¬shadow p (loc i x (↑(y-1)))) := by
  constructor
  · rintro ⟨u,hu,hr,h⟩
    have he : (0 < x ∧ u = loc i (↑(x-1)) y) ∨ (0 < y ∧ u = loc i x (↑(y-1))) := by
      rw [loc_rad] at hr
      unfold rad at hr
      simp only [Adj,loc,xy,sgn,Prod.ext_iff] at hu ⊢
      split_ifs at * <;> rcases hu with ⟨_,_|_⟩|⟨_,_|_⟩ <;> omega
    rcases he with ⟨hx,rfl⟩|⟨hy,rfl⟩
    · exact .inl ⟨hx,h⟩
    · exact .inr ⟨hy,h⟩
  · rintro (⟨hx,h⟩|⟨hy,h⟩)
    · refine ⟨_,?_,?_,h⟩
      · have := loc_adj (rev i) y (↑(x-1))
        rwa [rev_loc,rev_loc,show (↑(x-1):ℤ)+1 = x by omega] at this
      · rw [loc_rad,loc_rad]; omega
    · refine ⟨_,?_,?_,h⟩
      · have := loc_adj i x (↑(y-1))
        rwa [show (↑(y-1):ℤ)+1 = y by omega] at this
      · rw [loc_rad,loc_rad]; omega

end
end Grid
