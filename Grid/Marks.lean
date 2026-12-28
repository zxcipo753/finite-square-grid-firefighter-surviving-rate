module
public import Grid.Transition

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan} {T : ℕ} {i : Arm}

lemma on_row (i : Arm) (x k : ℕ) : ray i (x+k) k = loc i x k := by
  rw [ray,Nat.add_sub_cancel]

lemma extend_head {t k : ℕ} (h : k ≤ P p i t) (ht : k ≤ t)
    (hs : shadow p (ray i t k)) : k < P p i t := by
  apply head_intro ht
  intro j hj
  rcases hj.eq_or_lt with rfl | hh
  · exact hs
  · exact (head_mem (hh.trans_le h)).2

lemma trace_row (p : Plan) (i : Arm) (k x : ℕ) (hk : 0 < k)
    (hs : shadow p (loc i x k))
    (hn : ∀ z : ℕ, 1 ≤ z → z ≤ x → ¬eff p (loc i z k)) :
    x < P p (rev i) (x+k) := by
  induction x with
  | zero =>
    apply extend_head (Nat.zero_le _) (Nat.zero_le _)
    simpa [ray,rev_loc] using hs
  | succ x ih =>
    have hh : ¬falling p (loc i (↑(x+1:ℕ)) k) :=
      ((shadow_rule (by rw [loc_rad]; omega)).mp hs).resolve_right (hn _ (by omega) le_rfl)
    rw [parents] at hh
    have hpar : shadow p (loc i x k) :=
      by_contra fun h => hh (.inl ⟨by omega,by simpa using h⟩)
    have h1 := ih hpar (fun z hz he => hn z hz (by omega))
    have h2 := P_mono p (rev i) (show x+k ≤ x+1+k by omega)
    apply extend_head (by omega) (by omega)
    rw [ray,rev_loc,show x+1+k-(x+1)=k by omega]
    exact hs

lemma no_later {x k r : ℕ} (h : k < P p i r) (hr : r < x+k) :
    ¬eff p (loc i x k) := by
  have hk := (head_mem h).1
  have h' : k < P p i (x+k-1) := h.trans_le (P_mono p i (by omega))
  have hh := (propagate_site h').1
  rw [show x+k-1+1=x+k by omega,on_row] at hh
  exact fun he => hh he.1

def marksAt (p : Plan) (i : Arm) (T k : ℕ) :=
  (Icc 1 T).filter fun z : ℕ => eff p (loc (flip i) z k) ∧ z+k ≤ T

def mark (p : Plan) (i : Arm) (T k : ℕ) :=
  if h : (marksAt p i T k).Nonempty then (marksAt p i T k).max' h else 0

lemma mark_spec (hp : Legal R p) {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ T)
    (hq : k ≤ qLen p i r) :
    1 ≤ mark p i T k ∧ mark p i T k + k ≤ r := by
  have hh : k < P p (flip i) r := by unfold qLen at hq; omega
  have hb := heads hp (flip i) r
  have hex : (marksAt p i T k).Nonempty := by
    by_contra hn
    have h := trace_row p (flip i) k (r-k) hk (head_mem hh).2 (by
      intro z hz he heff
      exact hn ⟨z,mem_filter.mpr ⟨mem_Icc.mpr (by omega),heff,by omega⟩⟩)
    rw [Nat.sub_add_cancel (by omega : k ≤ r)] at h
    omega
  unfold mark
  simp only [hex, ↓reduceDIte]
  obtain ⟨hm,he,_⟩ := mem_filter.mp (max'_mem (marksAt p i T k) hex)
  exact ⟨(mem_Icc.mp hm).1,le_of_not_gt (fun hn => no_later hh hn he)⟩

lemma mark_eff {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) (hr : x+k ≤ T)
    (hq : k ≤ qLen p i (x+k)) (he : eff p (loc (flip i) x k)) :
    mark p i T k = x := by
  have hm : x ∈ marksAt p i T k := mem_filter.mpr ⟨mem_Icc.mpr (by omega),he,hr⟩
  have hn : (marksAt p i T k).Nonempty := ⟨x,hm⟩
  unfold mark
  simp only [hn, ↓reduceDIte]
  refine le_antisymm ?_ (le_max' _ _ hm)
  by_contra! h
  have hh : k < P p (flip i) (x+k) := by unfold qLen at hq; omega
  exact no_later hh (Nat.add_lt_add_right h k) (mem_filter.mp (max'_mem _ hn)).2.1

def xSigned (i : Arm) (v : Point) : ℤ :=
  if i.2 then sgn i.1.2 v.2 else sgn i.1.1 v.1

lemma xSigned_loc (i : Arm) (x : ℕ) (y : ℤ) : xSigned i (loc i x y) = (x : ℤ) := by
  obtain ⟨q,b⟩ := i; cases b <;> simp [xSigned,loc,xy,sgn] <;> split <;> simp

def blocked (R : Board) (p : Plan) (i : Arm) (T : ℕ) :=
  (Icc 1 (qLen p i T)).image (mark p i T) ∪ (spent R p T).image (fun v => (xSigned i v).toNat)
def free (R : Board) (p : Plan) (i : Arm) (T : ℕ) :=
  Ico 1 (D R i) \ blocked R p i T

lemma available {x : ℕ} (hx : x ∈ free R p i T) {y : ℤ}
    (hv : loc i x y ∈ R.sites)
    (he : ¬eff p (loc i x y)) : ¬Protected p T (loc i x y) := by
  intro hpr
  have hs : loc i x y ∈ spent R p T :=
    mem_filter.mpr ⟨hv,hpr,fun h => he (mem_ball.mp h).2⟩
  exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_image.mpr ⟨_,hs,by rw [xSigned_loc]; rfl⟩))

lemma blocked_bound (R : Board) (p : Plan) (i : Arm) (T : ℕ) :
    count (blocked R p i T) ≤ (qLen p i T:ℤ) + L R p T := by
  have h := card_union_le ((Icc 1 (qLen p i T)).image (mark p i T))
    ((spent R p T).image (fun v => (xSigned i v).toNat))
  have he := h.trans (Nat.add_le_add card_image_le card_image_le)
  rw [Nat.card_Icc] at he
  unfold blocked L count
  omega

lemma q_mono (p : Plan) (i : Arm) : Monotone (qLen p i) := by
  intro r s h
  exact Nat.sub_le_sub_right (P_mono p (flip i) h) _

lemma blocked_right (hp : Legal R p) {x y r : ℕ} (hr : r ≤ T) (he : r = x+y-1) :
    count ((blocked R p i T).filter fun z => x < z) ≤
      (qLen p i T:ℤ) - qLen p i r + y + L R p T := by
  let hi := (Icc 1 y ∪ Ico (qLen p i r+1) (qLen p i T+1))
  have hs : ((blocked R p i T).filter fun z => x < z) ⊆
      hi.image (mark p i T) ∪ (spent R p T).image (fun v => (xSigned i v).toNat) := by
    intro z hz
    obtain ⟨hz,hx⟩ := mem_filter.mp hz
    rcases mem_union.mp hz with hm|hm
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
      rw [mem_Icc] at hk
      apply mem_union_left
      apply mem_image_of_mem
      unfold hi
      rw [mem_union,mem_Icc,mem_Ico]
      by_cases h : k ≤ qLen p i r
      · have := mark_spec hp hk.1 hr h
        omega
      · omega
    · exact mem_union_right _ hm
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hc : hi.card ≤ y + (qLen p i T - qLen p i r) := by
    unfold hi
    apply (card_union_le _ _).trans
    rw [Nat.card_Icc,Nat.card_Ico]; omega
  have := q_mono p i hr
  unfold count L
  unfold count
  omega

end
end Grid
