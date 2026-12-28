module
public import Grid.Clip
public import Grid.Late
public import Grid.Rank

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan} {t T : ℕ}

def spent (R : Board) (p : Plan) (T : ℕ) :=
  R.sites.filter fun v => Protected p T v ∧ v ∉ ball R.N (eff p)
def L (R : Board) (p : Plan) (T : ℕ) := count (spent R p T)
def H (p : Plan) (T : ℕ) : ℤ := T - K p T - A p T
def cost (p : Plan) (t : ℕ) := Q p t + W p t
def C (p : Plan) (T : ℕ) := ∑ i ∈ range T, cost p (i+1)
def Good (R : Board) (p : Plan) (t : ℕ) :=
  (∀ i, (t:ℤ)-R.d ≤ Zarm R p t i) ∧ 2*((t:ℤ)-R.d) ≤ A p t + K p t

lemma q_bound (hp : Legal R p) (ht : T ≤ t) (hn : t ≤ R.N) : L R p T ≤ Q p t := by
  have h : (spent R p T ∪ ball t (eff p)).card ≤ (Icc 1 t).card := by
    have hpr : ∀ v ∈ spent R p T ∪ ball t (eff p), Protected p t v := by
      intro v hv
      rcases mem_union.mp hv with hv|hv
      · have hh := (mem_filter.mp hv).2.1
        exact ⟨hh.1,hh.2.trans ht⟩
      · obtain ⟨hr,_,h1,h2⟩ := mem_ball.mp hv
        exact ⟨h1,h2.trans hr⟩
    apply card_le_card_of_injOn p
    · intro v hv; exact mem_Icc.mpr (hpr _ hv)
    · intro u hu v _ he; exact hp.one _ _ (hpr _ hu).1 he
  have hd : Disjoint (spent R p T) (ball t (eff p)) := by
    rw [disjoint_left]
    intro v hv h
    exact (mem_filter.mp hv).2.2 (mem_ball.mpr ⟨(mem_ball.mp h).1.trans hn,(mem_ball.mp h).2⟩)
  rw [card_union_of_disjoint hd,Nat.card_Icc] at h
  unfold L Q count; omega

lemma K_mono (p : Plan) : Monotone (K p) := by
  apply monotone_nat_of_le_succ
  intro i; unfold K; rw [sum_range_succ]; exact le_add_of_nonneg_right (bit_nn _)

lemma U_nn (hp : Legal R p) (i : Arm) (t : ℕ) : 0 ≤ U p i t := by
  have h := U_mono p i (Nat.zero_le t)
  have := arm_gap (propagation hp 0).2 i
  have := arm_gap (propagation hp 0).2 (flip i)
  unfold U qLen at *
  rw [A_zero] at h
  omega

lemma Z_mono {u : ℕ} (h : t ≤ u) (R : Board) (p : Plan) (i : Arm) :
    Zarm R p t i + K p u - K p t ≤ Zarm R p u i := by
  have hu := U_mono p i h
  have := P_mono p (flip i) h
  unfold U qLen at hu
  unfold Zarm; omega

lemma H_range (hp : Legal R p) (t : ℕ) : Q p t ≤ H p t ∧ 0 ≤ H p t ∧ H p t ≤ t := by
  have := runs hp t
  have := budget hp t
  have := KW_nn p t
  have := A_mono p (Nat.zero_le t)
  have := A_zero p
  unfold H; omega

lemma transition (hp : Legal R p) :
    ∃ T, R.d ≤ T ∧ T ≤ R.N ∧ (∀ t ≤ T, Good R p t) ∧ (T < R.N → ¬Good R p (T+1)) := by
  have hh : ∀ t ≤ R.d, Good R p t := by
    intro t ht
    have := KW_nn p t
    constructor
    · intro i
      have := dims R i
      have hu := U_nn hp i t
      unfold U at hu
      unfold Zarm; omega
    · have := A_mono p (Nat.zero_le t)
      have := A_zero p
      omega
  let j := firstGap (Good R p) R.N
  have h1 : R.d < j := by
    by_contra! e
    have : j ≤ R.N := by unfold Board.N; omega
    exact (gap_spec (Good R p) R.N).resolve_left (not_lt.mpr this) (hh j e)
  have h2 : j ≤ R.N+1 := by
    by_contra! e
    have := (before_gap e).1
    omega
  refine ⟨j-1,by omega,by omega,fun t h => (before_gap (show t < j by omega)).2,?_⟩
  intro ht
  rw [show j-1+1=j by omega]
  exact (gap_spec _ _).resolve_left (show ¬ R.N < j by omega)

lemma clip_cases (hp : Legal R p) (hd : R.d < t) (ht : t ≤ R.N) :
    excess R p t ≤ 1-Q p t-W p t ∨
    (∃ i, excess R p t ≤ t-(R.d:ℤ)-Zarm R p t i-Q p t-W p t ∧
      (1 < excess R p t → 1 ≤ m p t)) ∨
    (excess R p t ≤ 2*(t-(R.d:ℤ))-A p t-K p t-Q p t-W p t ∧
      (1 < excess R p t → 2 ≤ m p t)) := by
  by_cases hv : ∃ i, visible R p t i
  · obtain ⟨i,hi⟩ := hv
    by_cases hu : ∀ j, visible R p t j → j = i
    · exact .inr (.inl ⟨i,clip_one hp hd ht hi hu⟩)
    push Not at hu
    obtain ⟨j,hj,he⟩ := hu
    exact .inl (clip_many hp hd he hj hi)
  · exact .inr (.inr (clip_none hp hd ht (not_exists.mp hv)))

lemma early (hp : Legal R p) (ht : T ≤ R.N) (hg : ∀ t ≤ T, Good R p t) :
    ∑ j ∈ range T, excess R p (j+1) ≤ (T:ℤ)-C p T := by
  rw [C,show (T:ℤ) = ∑ _i ∈ range T, (1:ℤ) by simp,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  obtain ⟨ha,hb⟩ := hg (j+1) h
  unfold cost
  by_cases hd : j+1 ≤ R.d
  · have := clip_early hp hd; omega
  rcases clip_cases hp (lt_of_not_ge hd) (Nat.le_trans h ht) with h|⟨i,h,_⟩|⟨h,_⟩
  · omega
  · have := ha i; omega
  · omega

lemma charge (p : Plan) (T j : ℕ) :
    (∑ i ∈ range j, m p (T+(i+1))) ≤ K p (T+(j+1)) + W p (T+(j+1)) - K p T := by
  induction j with
  | zero =>
    rw [sum_range_zero,Nat.zero_add]
    have := KW_nn p T
    have := KW_step p T
    have := m_nn p T
    omega
  | succ j ih =>
    rw [sum_range_succ]
    rw [← Nat.add_assoc T (j+1) 1]
    have := KW_step p (T+(j+1))
    omega

lemma late (hp : Legal R p) (hd : R.d ≤ T) (ht : T ≤ R.N) (hg : Good R p T) :
    let w := R.N-T
    4 * ∑ j ∈ range w, excess R p (T+(j+1)) ≤
      8*(w:ℤ) + max ((w:ℤ)-L R p T) 0 ^ 2 + H p T ^ 2 := by
  intro w
  apply late_sum _ (fun j => m p (T+(j+1))) ((T:ℤ)-R.d-R.d+H p T)
  · have := R.ab
    have := R.bc
    have := R.cd
    unfold Board.N at ht; unfold w Board.N; omega
  intro j hj
  have hn : T+(j+1) ≤ R.N := by unfold w at hj; omega
  have hq := q_bound hp (show T ≤ T+(j+1) by omega) hn
  have hm := charge p T j
  refine ⟨m_nn _ _,?_⟩
  by_cases he : excess R p (T+(j+1)) ≤ 1
  · exact .inl he
  right
  rcases clip_cases hp (show R.d < T+(j+1) by omega) hn with h|⟨i,h,h'⟩|⟨h,h'⟩
  · have := budget hp (T+(j+1))
    have := KW_nn p (T+(j+1))
    omega
  · have := Z_mono (show T ≤ T+(j+1) by omega) R p i
    have := hg.1 i
    exact .inl ⟨h' (by omega),by omega⟩
  · have := A_mono p (show T ≤ T+(j+1) by omega)
    exact .inr ⟨h' (by omega),by unfold H; omega⟩

lemma rank (hp : Legal R p) (T : ℕ) :
    (∑ r ∈ range T, deficit (A p) (K p T) r) ≤ C p T ∧
    H p T*(H p T-1) ≤ 2*C p T ∧
    H p T^2-2*H p T ≤ 4*∑ r ∈ range T,
      max (deficit (A p) (K p T) r - ((T:ℤ)-r)) 0 := by
  have he : (∑ r ∈ range T, deficit (A p) (K p T) r) ≤ C p T := by
    apply rank_sum _ _ _ _ (A_mono p) (A_zero p).ge (by simp [K]) (K_mono p)
    · intro i
      unfold K; rw [sum_range_succ,bit]; split <;> omega
    · intro i; exact add_nonneg (budget hp i) (KW_nn p i).2
    · intro i h
      have hm : m p i = 0 := by
        unfold K at h; rw [sum_range_succ,bit] at h
        have := m_nn p i
        split at h <;> omega
      obtain ⟨_,ha,_,hf⟩ := runs hp i
      have := hf.mp hm
      unfold cost; omega
  have ht := H_range hp T
  obtain ⟨h1,h2⟩ := deficit_bounds (A p) (K p T) T (A_mono p) (H p T) rfl ht.2.2 ht.2.1
  exact ⟨he,by omega,h2⟩

end
end Grid
