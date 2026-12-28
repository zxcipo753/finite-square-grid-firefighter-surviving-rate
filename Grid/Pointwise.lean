module
public import Grid.Return
public import Grid.Wall

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan}

def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  (range m).biUnion fun j => {j} ×ˢ range (j+1)
lemma triangle_size (m : ℕ) :
    2 * count (triangle m) = m*((m:ℤ)+1) := by
  have hd : (range m : Set ℕ).PairwiseDisjoint (fun j => ({j}:Finset ℕ) ×ˢ range (j+1)) := by
    intro j _ k _ h
    rw [Function.onFun,disjoint_left]
    intro v hj hk
    simp only [mem_product,mem_singleton] at hj hk; exact h (hj.1.symm.trans hk.1)
  rw [count,triangle,card_biUnion hd,Nat.cast_sum]
  simp only [card_product,card_singleton,one_mul,card_range,Nat.cast_succ,sum_add_distrib,
    sum_const,nsmul_eq_mul]
  linarith [twice_sum m]

def far (R : Board) := R.sites.filter fun v => R.N < rad v
lemma far_bound (R : Board) :
    2*count (far R) ≤
      ((R.c:ℤ)-R.a)*(R.c-R.a+1:ℤ) + ((R.b:ℤ)-R.a)*(R.b-R.a+1:ℤ) := by
  let place (pos : Bool) (z : ℕ × ℕ) : Point := ((R.d:ℤ)-z.2,sgn pos (R.a+(z.1:ℤ)+1))
  have sub : far R ⊆ (triangle (R.c-R.a)).image (place true) ∪
      (triangle (R.b-R.a)).image (place false) := by
    intro v hv
    obtain ⟨hv,hr⟩ := mem_filter.mp hv
    rw [Board.inside] at hv
    unfold Board.N rad at hr
    have := R.ab
    have := R.bc
    have := R.cd
    let j := v.2.natAbs-R.a-1
    let k := ((R.d:ℤ)-v.1).toNat
    have hh : k ≤ j := by unfold j k; omega
    have hm : ∀ m, j < m → (j,k) ∈ triangle m := by
      intro m hj
      exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_product.mpr
        ⟨mem_singleton.mpr rfl,mem_range.mpr (Nat.lt_succ_of_le hh)⟩⟩
    rw [mem_union]
    by_cases h : 0 ≤ v.2
    · exact Or.inl (mem_image.mpr ⟨(j,k),hm _ (by unfold j; omega),
        by simp only [place,sgn,↓reduceIte,Prod.ext_iff]; unfold j k; omega⟩)
    · exact Or.inr (mem_image.mpr ⟨(j,k),hm _ (by unfold j; omega),
        by simp only [place,sgn,Bool.false_eq_true,↓reduceIte,Prod.ext_iff]; unfold j k; omega⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hc := triangle_size (R.c-R.a)
  have hb := triangle_size (R.b-R.a)
  rw [Nat.cast_sub (R.ab.trans R.bc)] at hc
  rw [Nat.cast_sub R.ab] at hb
  unfold count at hc hb ⊢
  omega

lemma comparison (R : Board) :
    count (far R) + (∑ i ∈ range R.N, b R (i+1)) ≤ R.B + R.b - R.a := by
  have he : R.N = R.d+R.a := by unfold Board.N; omega
  have h : ∑ i ∈ range R.N, max ((↑(i+1):ℤ)-R.d) 0 =
      ∑ i ∈ range R.a, ((i:ℤ)+1) := by
    rw [he,sum_range_add,sum_eq_zero (s:=range R.d) (by
      intro i hi; rw [mem_range] at hi; omega),zero_add]
    apply sum_congr rfl; intros; omega
  simp only [Nat.cast_succ] at h
  simp only [b,sum_sub_distrib,← mul_sum,h,Nat.cast_succ,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul]
  have hn : (R.N:ℤ) = R.b+(R.c:ℤ) := by unfold Board.N; have := R.square; omega
  have hd : (R.d:ℤ) = R.b+(R.c:ℤ)-R.a := by have := R.square; omega
  have ht := twice_sum R.N
  have hf := far_bound R
  unfold Board.B Board.n
  rw [Nat.cast_succ,hd]
  rw [hn] at ht ⊢
  linarith only [ht,twice_sum R.a,hf]

lemma excess_total (hp : Legal R p) :
    (∑ j ∈ range R.N, excess R p (j+1)) - X R p ≤ 4*R.N := by
  obtain ⟨T,hd,ht,hg,hf⟩ := transition hp
  have hh := early hp ht hg
  rcases ht.eq_or_lt with rfl|ht'
  · have : 0 ≤ C p R.N := sum_nonneg (fun j _ => add_nonneg (budget hp _) (KW_nn p _).2)
    have : 0 ≤ X R p := count_nn _
    omega
  have h1 := late hp hd ht (hg T le_rfl)
  have h2 := target hp hd ht' (hg T le_rfl) (hf ht')
  have he : (∑ j ∈ range R.N, excess R p (j+1)) =
      (∑ j ∈ range T, excess R p (j+1)) +
       ∑ j ∈ range (R.N-T), excess R p (T+(j+1)) := by
    have h := sum_range_add (fun j => excess R p (j+1)) T (R.N-T)
    rw [Nat.add_sub_of_le ht] at h
    simpa only [Nat.add_assoc] using h
  rw [he]
  omega

lemma eventual (R : Board) (p : Plan) :
    count (saved R p) + X R p ≤ count (far R) + count (ball R.N (onBoard R p)) := by
  let back := ball R.N (fun v => onBoard R p v ∧ ∃ t, fire R p t v)
  have hs : saved R p ∪ back ⊆ far R ∪ ball R.N (onBoard R p) := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨hs,hf⟩ := mem_filter.mp h
      by_cases hr : R.N < rad v
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,hr⟩)
      have hh : shadow p v := by_contra fun hn => hf _ (clear_fire hs hn)
      exact mem_union_right _ (mem_ball.mpr ⟨by omega,hh,hs⟩)
    · exact mem_union_right _ (mem_ball.mpr ⟨(mem_ball.mp h).1,(mem_ball.mp h).2.1⟩)
  have hd : Disjoint (saved R p) back := by
    rw [disjoint_left]
    intro v hv hb
    obtain ⟨t,ht⟩ := (mem_ball.mp hb).2.2
    exact (mem_filter.mp hv).2 t ht
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd] at h
  unfold X count
  unfold back at h
  omega

lemma upper (hp : Legal R p) : count (saved R p) ≤ R.B + 5*R.N := by
  have he : ∀ t, count (ball t (onBoard R p)) =
      (∑ j ∈ range t, excess R p (j+1)) + ∑ j ∈ range t, b R (j+1) := by
    intro t
    induction t with
    | zero => rw [ball_zero (by simp [onBoard,origin])]; simp
    | succ t ih =>
      rw [ball_step,ih,sum_range_succ,sum_range_succ]
      unfold excess; ring
  have := eventual R p
  have := he R.N
  have := excess_total hp
  have := comparison R
  have : R.b ≤ R.N := by unfold Board.N; have := R.square; omega
  omega

theorem pointwise_board (R : Board) :
    R.B ≤ optimum R ∧ optimum R ≤ R.B + 5*R.N := by
  obtain ⟨p,hp,he⟩ := attained R
  exact ⟨wall_lower R,he.symm ▸ upper hp⟩

/-- Theorem 1, with the source specified before play. -/
theorem pointwise {n : ℕ} (_hn : 2 ≤ n) (o : Source n) :
    let R := sourceBoard o
    (n:ℤ)*R.d-R.b*((R.c:ℤ)+1) ≤ optimum R ∧
      optimum R ≤ (n:ℤ)*R.d-R.b*((R.c:ℤ)+1)+5*((n:ℤ)-1) := by
  have h := pointwise_board (sourceBoard o)
  have he : ((sourceBoard o).N:ℤ) = (n:ℤ)-1 := by
    have := source_n o; unfold Board.n at this; omega
  simpa only [Board.B,source_n,he] using h

end
end Grid
