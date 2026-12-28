module
public import Grid.Geometry

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def ball (t : ℕ) (f : Point → Prop) :=
  ((Icc (-(t:ℤ)) t) ×ˢ (Icc (-(t:ℤ)) t)).filter fun v => rad v ≤ t ∧ f v
@[simp] lemma mem_ball {t : ℕ} {f : Point → Prop} {v : Point} :
    v ∈ ball t f ↔ rad v ≤ t ∧ f v := by
  rw [ball,mem_filter,mem_product,mem_Icc,mem_Icc]
  exact ⟨And.right, fun h => ⟨by unfold rad at h; omega,h⟩⟩

def shell (t : ℕ) (f : Point → Prop) := (ball t f).filter fun v => rad v = t
@[simp] lemma mem_shell {t : ℕ} {f : Point → Prop} {v : Point} :
    v ∈ shell t f ↔ rad v = t ∧ f v := by
  simp only [shell,mem_filter,mem_ball]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩⟩

lemma ball_step (t : ℕ) (f : Point → Prop) :
    count (ball (t+1) f) = count (ball t f) + count (shell (t+1) f) := by
  have he : ball (t+1) f = ball t f ∪ shell (t+1) f := by
    ext v
    simp only [mem_ball,mem_union,mem_shell]
    grind
  unfold count
  rw [he,card_union_of_disjoint,Nat.cast_add]
  rw [disjoint_left]; simp only [mem_ball,mem_shell]; intros; omega

lemma ball_zero {f : Point → Prop} (hf : ¬ f (0,0)) : count (ball 0 f) = 0 := by
  have he : ball 0 f = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ h
    simp only [mem_ball,rad] at h
    exact hf (by rw [show x = 0 by omega,show y = 0 by omega] at h; exact h.2)
  simp [he,count]

def axisPt (q : Quad) (t : ℕ) : Point :=
  if q.2 then (sgn q.1 t,0) else (0,sgn q.1 t)

def seqAt (f : Point → Prop) (i : Arm) (t j : ℕ) := f (ray i t j)
def interior (f : Point → Prop) (q : Quad) (t : ℕ) :=
  body (seqAt f (q,false) t) t

def sector (t : ℕ) (f : Point → Prop) (q : Quad) :=
  ((interior f q t).image (ray (q,false) t)) ∪
  ({axisPt q t} : Finset Point).filter f

lemma ray_info {q : Quad} {t j : ℕ} (hj : 1 ≤ j ∧ j < t) :
    let v := ray (q,false) t j
    v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ (decide (0 < v.1),decide (0 < v.2)) = q ∧
    v.2.natAbs = j := by
  obtain ⟨u,v⟩ := q
  cases u <;> cases v <;> simp [ray,loc,xy,sgn] <;> omega

lemma axis_info {q : Quad} {t : ℕ} (ht : 0 < t) :
    let v := axisPt q t
    (v.1 = 0 ∨ v.2 = 0) ∧ (decide (0 < v.1 + v.2),decide (v.2 = 0)) = q ∧
    rad v = t := by
  obtain ⟨u,v⟩ := q
  cases u <;> cases v <;> simp [axisPt,sgn,rad,ht,ht.ne']

lemma sector_size (t : ℕ) (f : Point → Prop) (q : Quad) :
    count (sector t f q) = count (interior f q t) + bit (f (axisPt q t)) := by
  have hb : ∀ j ∈ interior f q t, 1 ≤ j ∧ j < t :=
    fun _ h => mem_Ico.mp (mem_filter.mp h).1
  unfold sector count
  rw [card_union_of_disjoint,card_image_of_injOn,Nat.cast_add]
  · rw [filter_singleton]; by_cases h : f (axisPt q t) <;> simp [bit,h]
  · intro i hi j hj h
    exact (ray_info (q:=q) (hb _ hi)).2.2.2.symm.trans
      ((congrArg (fun v : Point => v.2.natAbs) h).trans (ray_info (q:=q) (hb _ hj)).2.2.2)
  · rw [disjoint_left]
    intro v hv h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have he := mem_singleton.mp (mem_filter.mp h).1
    obtain ⟨h1,h2,_⟩ := ray_info (q:=q) (hb _ hj)
    rw [he] at h1 h2
    exact (axis_info (q:=q) (show 0 < t by have := hb _ hj; omega)).1.elim h1 h2

def owner (v : Point) : Quad :=
  if v.1 = 0 ∨ v.2 = 0 then (decide (0 < v.1 + v.2),decide (v.2 = 0))
  else (decide (0 < v.1),decide (0 < v.2))

lemma sector_mem {v : Point} {t : ℕ} {f : Point → Prop} {q : Quad} (ht : 0 < t) :
    v ∈ sector t f q ↔ v ∈ shell t f ∧ owner v = q := by
  rw [sector,mem_union,mem_image,mem_filter,mem_singleton,mem_shell]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨rfl,hv⟩)
    · obtain ⟨hj,h⟩ := mem_filter.mp hj
      rw [mem_Ico] at hj
      obtain ⟨h1,h2,he,_⟩ := ray_info (q:=q) hj
      exact ⟨⟨ray_rad _ hj.2.le,h⟩,by simpa only [owner,h1,h2,or_self,↓reduceIte] using he⟩
    · obtain ⟨h1,he,hr⟩ := axis_info (q:=q) ht
      exact ⟨⟨hr,hv⟩,by simp only [owner,h1,↓reduceIte,he]⟩
  · rintro ⟨⟨hr,hf⟩,rfl⟩
    by_cases h : v.1 = 0 ∨ v.2 = 0
    · right
      refine ⟨?_,hf⟩
      simp [axisPt,owner,h,sgn,Prod.ext_iff]
      unfold rad at hr
      split_ifs <;> omega
    · left
      have he : ray (owner v,false) t v.2.natAbs = v := by
        simp only [ray,loc,xy,owner,h,sgn,Prod.ext_iff,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte]
        unfold rad at hr
        split_ifs <;> omega
      refine ⟨v.2.natAbs, mem_filter.mpr ⟨mem_Ico.mpr ?_,?_⟩,he⟩
      · unfold rad at hr; omega
      · unfold seqAt; rwa [he]

lemma shell_size {t : ℕ} {f : Point → Prop} (h0 : ¬ f (0,0)) :
    count (shell t f) = (∑ q, count (interior f q t)) + ∑ q, bit (f (axisPt q t)) := by
  by_cases ht : t=0
  · subst t
    have hz : ∀ q, axisPt q 0 = (0,0) := by
      intro q; simp [axisPt,sgn]
    have he : shell 0 f = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ h
      simp only [mem_shell,rad] at h
      exact h0 (by rw [show x = 0 by omega,show y = 0 by omega] at h; exact h.2)
    simp [he,count,interior,body,hz,h0,bit]
  have hp := Nat.pos_of_ne_zero ht
  have he : shell t f = univ.biUnion (sector t f) := by
    ext v; simp only [mem_biUnion,mem_univ,true_and,sector_mem hp]; simp
  have hd : (↑(univ : Finset Quad) : Set Quad).PairwiseDisjoint (sector t f) := by
    intro i _ j _ h
    rw [Function.onFun,disjoint_left]
    intro v hi hj
    exact h ((sector_mem hp |>.mp hi).2.symm.trans (sector_mem hp |>.mp hj).2)
  rw [he,count,card_biUnion hd,Nat.cast_sum,← sum_add_distrib]
  exact sum_congr rfl (fun q _ => sector_size _ _ _)

end
end Grid
