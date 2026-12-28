module
public import Grid.Shell

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def P (p : Plan) (i : Arm) (t : ℕ) := firstGap (seqAt (shadow p) i t) t
def qLen (p : Plan) (i : Arm) (t : ℕ) := P p (flip i) t - 1
def lost (p : Plan) (q : Quad) (t : ℕ) :=
  starts (seqAt (shadow p) (q,false) t) t
def m (p : Plan) (t : ℕ) := ∑ q, count (lost p q t)
def K (p : Plan) (t : ℕ) := ∑ j ∈ range t, bit (0 < m p j)
def W (p : Plan) (t : ℕ) := ∑ j ∈ range t, max (m p j - 1) 0
def Q (p : Plan) (t : ℕ) : ℤ := t - count (ball t (eff p))
def total (p : Plan) (t : ℕ) := count (shell t (shadow p))
def ax (p : Plan) (q : Quad) (t : ℕ) := bit (shadow p (axisPt q t))
def attached (p : Plan) (q : Quad) (t : ℕ) : ℤ :=
  ↑(P p (q,false) t - 1) + (↑(P p (q,true) t - 1) : ℤ)
def A (p : Plan) (t : ℕ) := (∑ q, attached p q t) + ∑ q, ax p q t
def f (p : Plan) (t : ℕ) := total p t - A p t

lemma not_eff_zero (p : Plan) : ¬eff p (0,0) := by simp [eff,falling,rad]

lemma budget {p : Plan} {R : Board} (hp : Legal R p) (t : ℕ) :
    0 ≤ Q p t := by
  have h : (ball t (eff p)).card ≤ (Icc 1 t).card := by
    apply card_le_card_of_injOn p
    · intro v hv
      obtain ⟨hr,_,h1,h2⟩ := mem_ball.mp hv
      exact mem_Icc.mpr ⟨h1,by omega⟩
    · intro u hu v _ he
      exact hp.one _ _ (mem_ball.mp hu).2.2.1 he
  rw [Nat.card_Icc] at h
  unfold Q count
  omega

lemma arm_gap {p : Plan} {t : ℕ} (h : total p t ≤ t) (i : Arm) : P p i t ≤ t := by
  by_contra! hn
  have hh : (range (t+1)).card ≤ (shell t (shadow p)).card := by
    apply card_le_card_of_injOn (ray i t)
    · intro j hj
      have ht := mem_range.mp hj
      exact mem_shell.mpr ⟨ray_rad i (by omega),
        (before_gap (show j < firstGap (seqAt (shadow p) i t) t by change j < P p i t; omega)).2⟩
    · intro j _ k _ he
      exact Int.ofNat_inj.mp (loc_inj he).2
  unfold total count at h
  rw [card_range] at hh
  omega

lemma m_nn (p : Plan) (t : ℕ) : 0 ≤ m p t :=
  sum_nonneg (fun _ _ => count_nn _)

lemma axis_step (p : Plan) (q : Quad) (t : ℕ) :
    ax p q (t+1) = ax p q t + bit (eff p (axisPt q (t+1))) := by
  let i : Arm := ((q.1,q.1),!q.2)
  have he : ∀ k : ℕ, axisPt q k = loc i k 0 := by
    intro k; obtain ⟨a,b⟩ := q; cases b <;> simp [axisPt,i,loc,xy,sgn]
  have hh := shadow_rule (p:=p) (v:=axisPt q (t+1))
    (by rw [(axis_info (q:=q) (Nat.succ_pos t)).2.2]; omega)
  have ha : falling p (axisPt q (t+1)) ↔ ¬shadow p (axisPt q t) := by
    rw [he,he,show (0:ℤ) = ↑(0:ℕ) by rfl,parents]
    simp
  have hn : eff p (axisPt q (t+1)) → ¬shadow p (axisPt q t) := fun h => ha.mp h.1
  unfold ax
  rw [bit,bit,bit]
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma interior_step (p : Plan) (q : Quad) (t : ℕ) :
    count (interior (shadow p) q (t+1)) =
      count (inherited (seqAt (shadow p) (q,false) t) t) + count (interior (eff p) q (t+1)) := by
  let s := seqAt (shadow p) (q,false) t
  let v := ray (q,false) (t+1)
  have hh : ∀ j < t, ¬falling p (v (j+1)) ↔ s j ∧ s (j+1) := by
    intro j hj
    unfold v s seqAt ray
    rw [parents,show t+1-(j+1)-1=t-(j+1) by omega,show t+1-(j+1)=t-j by omega]
    simp [show 0<t-j by omega,and_comm]
  have he : interior (shadow p) q (t+1) =
      (inherited s t).image Nat.succ ∪ interior (eff p) q (t+1) := by
    ext k
    simp only [interior,body,mem_filter,mem_Ico,mem_union,mem_image,inherited,mem_range]
    cases k with
    | zero => simp
    | succ j =>
      by_cases hj : j < t
      · have hr := shadow_rule (p:=p) (v:=v (j+1))
          (by unfold v; rw [ray_rad _ (by omega)]; omega)
        rw [hh j hj] at hr
        simp [hj,seqAt,v] at hr ⊢
        exact hr
      · simp [hj]
  unfold count
  rw [he,card_union_of_disjoint,card_image_of_injective _ Nat.succ_injective,Nat.cast_add]
  · rw [disjoint_left]
    intro k h he'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact (hh j (mem_range.mp h1)).mpr h2 (mem_filter.mp he').2.1

lemma shadow_step (p : Plan) (t : ℕ) (ht : total p t ≤ t) :
    total p (t+1) + m p t = total p t + count (shell (t+1) (eff p)) := by
  have hh : ∀ q, count (interior (shadow p) q (t+1)) + count (lost p q t) =
      count (interior (shadow p) q t) + count (interior (eff p) q (t+1)) := by
    intro q
    rw [interior_step,add_right_comm,lost,edge_count (arm_gap ht (q,false))]
    rfl
  have he := sum_congr (s₁:=univ) rfl (fun q _ => hh q)
  have ha := sum_congr (s₁:=univ) rfl (fun q _ => axis_step p q t)
  simp only [sum_add_distrib,ax] at he ha
  unfold total m
  rw [shell_size (origin p),shell_size (origin p),shell_size (not_eff_zero p)]
  linarith

lemma KW_step (p : Plan) (t : ℕ) :
    K p (t+1) + W p (t+1) = K p t + W p t + m p t := by
  unfold K W
  rw [sum_range_succ,sum_range_succ,bit]
  have := m_nn p t
  split <;> omega

lemma KW_nn (p : Plan) (t : ℕ) : 0 ≤ K p t ∧ 0 ≤ W p t :=
  ⟨sum_nonneg (fun _ _ => bit_nn _),sum_nonneg (fun _ _ => le_max_right _ _)⟩

lemma propagation {p : Plan} {R : Board} (hp : Legal R p) (t : ℕ) :
    total p t = (t:ℤ) - Q p t - K p t - W p t ∧ total p t ≤ t := by
  induction t with
  | zero =>
    have he : shell 0 (shadow p) = ball 0 (shadow p) := by
      ext v; rw [mem_shell,mem_ball,Nat.le_zero]
    simp [total,he,ball_zero (origin p),K,W,Q,ball_zero (not_eff_zero p)]
  | succ t ih =>
    have hs := shadow_step p t ih.2
    have hk := KW_step p t
    have hw := KW_nn p (t+1)
    have hq := budget hp (t+1)
    have he := ih.1
    unfold Q at he hq ⊢
    rw [ball_step] at hq ⊢
    omega

end
end Grid
