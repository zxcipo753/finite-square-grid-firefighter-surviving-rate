module
public import Grid.Propagation

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan}

lemma head_mem {i : Arm} {t j : ℕ} (h : j < P p i t) :
    j ≤ t ∧ shadow p (ray i t j) := before_gap h

lemma head_intro {i : Arm} {t j : ℕ} (hj : j ≤ t)
    (hs : ∀ k ≤ j, shadow p (ray i t k)) : j < P p i t := by
  by_contra! hn
  have := gap_spec (seqAt (shadow p) i t) t
  change t < P p i t ∨ ¬ shadow p (ray i t (P p i t)) at this
  exact (this.resolve_left (by omega)) (hs _ hn)

lemma head_clear (hp : Legal R p) (i : Arm) (t : ℕ) : ¬shadow p (ray i t (P p i t)) :=
  (gap_spec _ _).resolve_left (not_lt.mpr (arm_gap (propagation hp t).2 i))

lemma heads (hp : Legal R p) (i : Arm) (t : ℕ) : P p i t + P p (rev i) t ≤ t := by
  have hh := arm_gap (propagation hp t).2 i
  by_contra! hn
  have hm := (head_mem (show t - P p i t < P p (rev i) t by omega)).2
  rw [rev_ray i (by omega),Nat.sub_sub_self hh] at hm
  exact head_clear hp i t hm

lemma run_data (hp : Legal R p) (q : Quad) (t : ℕ) :
    attached p q t ≤ count (interior (shadow p) q t) ∧
    (count (lost p q t) = 0 ↔ count (interior (shadow p) q t) = attached p q t) := by
  let i : Arm := (q,false)
  have hr : firstGap (fun j => seqAt (shadow p) i t (t-j)) t = P p (rev i) t := by
    apply le_antisymm
    · apply gap_le
      have h := head_clear hp (rev i) t
      rwa [rev_ray i (arm_gap (propagation hp t).2 _)] at h
    · by_contra! hn
      have hg := arm_gap (propagation hp t).2 (rev i)
      have hs := gap_spec (fun j => seqAt (shadow p) i t (t-j)) t
      have hm := (head_mem hn).2
      rw [rev_ray i (by omega)] at hm
      exact (hs.resolve_left (by omega)) hm
  have h := body_bounds (s:=seqAt (shadow p) i t) (t:=t) rfl hr
    (arm_gap (propagation hp t).2 i)
  change (↑(P p i t - 1) : ℤ) + ↑(P p (rev i) t - 1) ≤ _ ∧
    (count (lost p q t) = 0 ↔ count (interior (shadow p) q t) =
      (↑(P p i t - 1) : ℤ) + ↑(P p (rev i) t - 1))
  unfold P at *
  simp only [count,lost,interior,i,← Nat.cast_add,Int.ofNat_inj,Nat.cast_le,Nat.cast_eq_zero] at *
  exact h.2

lemma runs (hp : Legal R p) (t : ℕ) :
    (∀ i, P p i t + P p (rev i) t ≤ t) ∧
    A p t + f p t = (t:ℤ)-Q p t-K p t-W p t ∧
    0 ≤ f p t ∧ (m p t = 0 ↔ f p t = 0) := by
  have he : f p t = ∑ q, (count (interior (shadow p) q t) - attached p q t) := by
    unfold f total A ax
    rw [shell_size (origin p),sum_sub_distrib]; ring
  refine ⟨fun i => heads hp i t,by unfold f; have := (propagation hp t).1; omega,?_⟩
  have hn : ∀ q ∈ (univ : Finset Quad), 0 ≤ count (interior (shadow p) q t) - attached p q t :=
    fun q _ => sub_nonneg.mpr (run_data hp q t).1
  rw [he,m,sum_eq_zero_iff_of_nonneg (fun _ _ => count_nn _),sum_eq_zero_iff_of_nonneg hn]
  exact ⟨sum_nonneg hn,forall_congr' fun q => forall_congr' fun _ =>
    (run_data hp q t).2.trans sub_eq_zero.symm⟩

lemma propagate_site {i : Arm} {t j : ℕ} (hj : j < P p i t) :
    ¬falling p (ray i (t+1) j) ∧ shadow p (ray i (t+1) j) := by
  obtain ⟨ht,h⟩ := head_mem hj
  have hn : ¬falling p (ray i (t+1) j) := by
    rw [ray,parents,show t+1-j-1 = t-j by omega]
    rintro (⟨_,hc⟩|⟨hp,hc⟩)
    · exact hc h
    · rw [show t+1-j = t-(j-1) by omega] at hc
      exact hc (head_mem (show j-1 < P p i t by omega)).2
  exact ⟨hn,(shadow_rule (by rw [ray_rad _ (by omega)]; omega)).mpr (.inl hn)⟩

lemma P_mono (p : Plan) (i : Arm) : Monotone (P p i) := by
  apply monotone_nat_of_le_succ
  intro t
  by_contra! h
  have he := head_intro (p:=p) (i:=i) (t:=t+1) (j:=P p i (t+1))
    (by have := (head_mem h).1; omega)
    (fun k hk => (propagate_site (show k < P p i t by omega)).2)
  omega

def axisId (i : Arm) : Quad := if i.2 then (i.1.2,false) else (i.1.1,true)
lemma axis_eq (i : Arm) (t : ℕ) : axisPt (axisId i) t = ray i t 0 := by
  obtain ⟨q,b⟩ := i
  cases b <;> simp [axisId,axisPt,ray,loc,xy,sgn]
lemma axis_bit (p : Plan) (i : Arm) (t : ℕ) :
    ax p (axisId i) t + (↑(P p i t - 1) : ℤ) = P p i t := by
  rw [ax,axis_eq]
  by_cases h : 0 < P p i t
  · rw [bit_yes (head_mem h).2]; omega
  · have hn : ¬shadow p (ray i t 0) :=
      fun hs => h (head_intro (Nat.zero_le t) (by simpa using hs))
    rw [bit_no hn]; omega

lemma flip_P (p : Plan) (i : Arm) (t : ℕ) : 0 < P p (flip i) t ↔ 0 < P p i t := by
  have h : ray (flip i) t 0 = ray i t 0 := by rw [ray,flip_loc,ray]; simp
  constructor
  · intro hl
    apply head_intro (Nat.zero_le t)
    simpa [h] using (head_mem hl).2
  · intro hl
    apply head_intro (Nat.zero_le t)
    simpa [h] using (head_mem hl).2

lemma take_term {α : Type} [Fintype α] (g : α → ℤ) (h : ∀ x, 0 ≤ g x) (i : α) :
    g i ≤ ∑ x, g x := single_le_sum (fun x _ => h x) (mem_univ i)
lemma take_two {α : Type} [Fintype α] {g : α → ℤ} (h : ∀ x, 0 ≤ g x) {i j : α}
    (hne : i ≠ j) : g i + g j ≤ ∑ x, g x := by
  have hs := sum_le_sum_of_subset_of_nonneg (f:=g) (subset_univ ({i,j} : Finset α))
    (fun x _ _ => h x)
  simpa [hne] using hs

lemma attached_rev (p : Plan) (i : Arm) (t : ℕ) :
    attached p i.1 t = (↑(P p i t - 1):ℤ) + ↑(P p (rev i) t - 1) := by
  obtain ⟨q,b⟩ := i
  cases b <;> simp [attached,rev,add_comm]

lemma ax_mono (p : Plan) (q : Quad) : Monotone (ax p q) := by
  apply monotone_nat_of_le_succ
  intro t; rw [axis_step]; exact le_add_of_nonneg_right (bit_nn _)

lemma att_mono (p : Plan) (q : Quad) : Monotone (attached p q) := by
  intro t u h
  have := P_mono p (q,false) h
  have := P_mono p (q,true) h
  unfold attached; omega

def U (p : Plan) (i : Arm) (t : ℕ) : ℤ := A p t - P p i t - qLen p i t

lemma U_mono (p : Plan) (i : Arm) : Monotone (U p i) := by
  intro t u h
  have h1 := take_two (g:=fun q => attached p q u - attached p q t)
    (fun q => sub_nonneg.mpr (att_mono p q h)) (flip_quad i)
  have h2 := take_term (fun q => ax p q u - ax p q t)
    (fun q => sub_nonneg.mpr (ax_mono p q h)) (axisId i)
  rw [sum_sub_distrib,attached_rev p (flip i),attached_rev p (flip i),attached_rev p i,
    attached_rev p i] at h1
  rw [sum_sub_distrib] at h2
  have := axis_bit p i u
  have := axis_bit p i t
  have := P_mono p (rev i) h
  have := P_mono p (rev (flip i)) h
  unfold U A qLen
  omega

lemma A_mono (p : Plan) : Monotone (A p) :=
  fun _ _ h => add_le_add (sum_le_sum fun q _ => att_mono p q h)
    (sum_le_sum fun q _ => ax_mono p q h)

lemma A_zero (p : Plan) : A p 0 = 0 := by
  have h : ∀ i, P p i 0 = 0 := by
    intro i
    apply Nat.eq_zero_of_not_pos
    intro hp
    have hh := (head_mem hp).2
    have he : ray i 0 0 = (0,0) := by simp [ray,loc,xy,sgn]
    rw [he] at hh
    exact origin p hh
  simp [A,attached,h,ax,axisPt,sgn,bit,origin]

end
end Grid
