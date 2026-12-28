module
public import Grid.Arms

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {R : Board} {p : Plan} {t : ℕ}

def onBoard (R : Board) (p : Plan) (v : Point) := shadow p v ∧ v ∈ R.sites
def b (R : Board) (t : ℕ) : ℤ := t - 2 * max ((t:ℤ)-R.d) 0
def excess (R : Board) (p : Plan) (t : ℕ) : ℤ := count (shell t (onBoard R p)) - b R t
def visible (R : Board) (p : Plan) (t : ℕ) (i : Arm) :=
  ∃ j < P p i t, ray i t j ∈ R.sites
def trim (R : Board) (p : Plan) (t : ℕ) (i : Arm) : ℕ :=
  if visible R p t i then t - D R i else P p i t
def shown (R : Board) (p : Plan) (t : ℕ) (q : Quad) :=
  count (interior (onBoard R p) q t)
def piece (R : Board) (p : Plan) (t : ℕ) (i : Arm) : ℤ :=
  (↑(P p i t - 1):ℤ) - ↑(trim R p t i - 1)
def Zarm (R : Board) (p : Plan) (t : ℕ) (i : Arm) :=
  A p t - P p i t + K p t + eta R i

lemma vis_len {i : Arm} (h : visible R p t i) : t-D R i < P p i t := by
  obtain ⟨j,hj,hs⟩ := h
  rw [ray,loc_board (by omega) (by omega)] at hs
  omega

lemma trim_le (R : Board) (p : Plan) (t : ℕ) (i : Arm) : trim R p t i ≤ P p i t := by
  unfold trim; split
  · exact (vis_len ‹_›).le
  · exact le_rfl

lemma trimmed {i : Arm} {j : ℕ} (h : j < trim R p t i) :
    shadow p (ray i t j) ∧ ray i t j ∉ R.sites := by
  have hh := lt_of_lt_of_le h (trim_le R p t i)
  refine ⟨(head_mem hh).2,fun hs => ?_⟩
  have hv : visible R p t i := ⟨j,hh,hs⟩
  simp only [trim,hv,↓reduceIte] at h
  rw [ray,loc_board (by omega) (by omega)] at hs
  omega

lemma quad_loss (hp : Legal R p) (q : Quad) (t : ℕ) :
    shown R p t q ≤ count (interior (shadow p) q t) - attached p q t +
      piece R p t (q,false) + piece R p t (q,true) := by
  let l := trim R p t (q,false)
  let r := trim R p t (q,true)
  have hlr : l+r ≤ t := le_trans (Nat.add_le_add (trim_le ..) (trim_le ..))
    (heads hp (q,false) t)
  let gone := Ico 1 l ∪ Ico (t-r+1) t
  have hs : gone.card = (l-1)+(r-1) := by
    unfold gone
    rw [card_union_of_disjoint,Nat.card_Ico,Nat.card_Ico]
    · omega
    · rw [disjoint_left]; simp only [mem_Ico]; intros; omega
  have hg : ∀ j ∈ gone, j ∈ interior (shadow p) q t ∧ j ∉ interior (onBoard R p) q t := by
    intro j hj
    simp only [gone,mem_union,mem_Ico] at hj
    have hh : shadow p (ray (q,false) t j) ∧ ray (q,false) t j ∉ R.sites := by
      rcases hj with hj|hj
      · exact trimmed hj.2
      · have h := trimmed (show t-j < trim R p t (rev (q,false)) from
          (show t-j < r by omega))
        rwa [rev_ray _ (by omega),Nat.sub_sub_self (by omega : j ≤ t)] at h
    exact ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),hh.1⟩,fun h => hh.2 (mem_filter.mp h).2.2⟩
  have sub : gone ∪ interior (onBoard R p) q t ⊆ interior (shadow p) q t := by
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · exact (hg j hj).1
    · obtain ⟨h1,h2⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨h1,h2.1⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr fun j h => (hg j h).2),hs] at h
  unfold shown piece attached count
  unfold l r at h
  omega

lemma axis_out (hd : R.d < t) (q : Quad) : axisPt q t ∉ R.sites := by
  have := R.ab
  have := R.bc
  have := R.cd
  simp only [Board.inside,axisPt,sgn]
  split_ifs <;> omega

lemma shown_sum (hd : R.d < t) (p : Plan) :
    count (shell t (onBoard R p)) = ∑ q, shown R p t q := by
  rw [shell_size (f:=onBoard R p) (by simp [onBoard,origin])]
  have he : ∀ q, bit (onBoard R p (axisPt q t)) = 0 :=
    fun q => bit_no (fun h => axis_out hd q h.2)
  simp_rw [he]; simp [shown]

lemma seen_bound (hp : Legal R p) (hd : R.d < t) :
    count (shell t (onBoard R p)) ≤ f p t + ∑ i, piece R p t i := by
  rw [shown_sum hd]
  have hh := sum_le_sum (s:=univ) (fun q _ => quad_loss hp q t)
  simp only [sum_add_distrib,sum_sub_distrib] at hh
  have he : ∑ i, piece R p t i =
      (∑ q, piece R p t (q,false)) + ∑ q, piece R p t (q,true) := by
    rw [show (univ : Finset Arm) = univ ×ˢ univ from rfl,sum_product]
    simp [sum_add_distrib,add_comm]
  unfold f total A ax
  rw [shell_size (origin p),he]
  linarith

lemma piece_info (hd : R.d < t) (p : Plan) (i : Arm) :
    (visible R p t i → piece R p t i = (P p i t:ℤ)-t+D R i) ∧
    (¬visible R p t i → piece R p t i = 0) ∧
    0 ≤ (↑(P p i t - 1):ℤ) - piece R p t i := by
  have := dims R i
  unfold piece trim
  split
  · rename_i h
    have := vis_len h
    exact ⟨fun _ => by omega,fun hn => (hn h).elim,by omega⟩
  · rename_i h
    exact ⟨fun hv => (h hv).elim,fun _ => by omega,by omega⟩

lemma quad_cap (hd : R.d < t) (ht : t ≤ R.N) (p : Plan) (q : Quad) :
    shown R p t q ≤ b R t + 1 := by
  let i : Arm := (q,false)
  have hs : interior (onBoard R p) q t ⊆ Icc (t-D R i) (D R (rev i)) := by
    intro j hj
    have hv : ray i t j ∈ R.sites := (mem_filter.mp hj).2.2
    rw [ray,loc_board (by omega) (by omega)] at hv
    exact mem_Icc.mpr (by omega)
  have hh := card_le_card hs
  rw [Nat.card_Icc] at hh
  have := dims R i
  have := R.ab
  have := R.bc
  have := R.cd
  unfold Board.N at ht
  unfold shown b count
  omega

lemma large_two (hd : R.d < t) (ht : t ≤ R.N) (he : 1 < excess R p t) :
    ∃ q r, q ≠ r ∧ 0 < shown R p t q ∧ 0 < shown R p t r := by
  unfold excess at he
  rw [shown_sum hd] at he
  have h : ∀ q, 0 ≤ shown R p t q := fun _ => count_nn _
  obtain ⟨q,hq⟩ : ∃ q, 0 < shown R p t q := by
    by_contra! hn
    have h0 := sum_nonpos (s:=univ) (fun q _ => hn q)
    have := quad_cap hd ht p (true,true)
    have := h (true,true)
    omega
  by_contra! hn
  have eq : ∑ r, shown R p t r = shown R p t q := by
    apply sum_eq_single_of_mem q (mem_univ _)
    intro r _ hr
    have := hn q r (Ne.symm hr) hq
    have := h r
    omega
  have := quad_cap hd ht p q
  omega

lemma missing (hp : Legal R p) (hd : R.d < t) {q : Quad}
    (hq : 0 < shown R p t q) (h : ∀ i : Arm, i.1 = q → ¬visible R p t i) :
    1 ≤ count (lost p q t) := by
  have hh := quad_loss hp q t
  rw [(piece_info hd p _).2.1 (h _ rfl),(piece_info hd p _).2.1 (h _ rfl)] at hh
  have he := (run_data hp q t).2
  have := count_nn (lost p q t)
  omega

lemma clip_early (hp : Legal R p) (hd : t ≤ R.d) :
    excess R p t ≤ -Q p t - W p t := by
  have hs : shell t (onBoard R p) ⊆ shell t (shadow p) :=
    fun _ h => mem_shell.mpr ⟨(mem_shell.mp h).1,(mem_shell.mp h).2.1⟩
  have hh : count (shell t (onBoard R p)) ≤ total p t := count_le hs
  have := (propagation hp t).1
  have := KW_nn p t
  unfold excess b
  omega

lemma clip_many (hp : Legal R p) (hd : R.d < t) {i j : Arm} (hne : i ≠ j)
    (hi : visible R p t i) (hj : visible R p t j) :
    excess R p t ≤ 1-Q p t-W p t := by
  have hh := take_two (g:=fun k => (↑(P p k t - 1):ℤ) - piece R p t k)
    (fun k => (piece_info hd p k).2.2) hne
  rw [sum_sub_distrib,(piece_info hd p i).1 hi,(piece_info hd p j).1 hj] at hh
  have he : ∑ k, (↑(P p k t - 1):ℤ) = ∑ q, attached p q t := by
    rw [show (univ : Finset Arm) = univ ×ˢ univ from rfl,sum_product]
    simp [attached,add_comm]
  rw [he] at hh
  have ha := take_term (fun q => ax p q t) (fun q => bit_nn _) (axisId i)
  have := axis_bit p i t
  have := vis_len hi
  have := dims R i
  have := dims R j
  have hs := seen_bound hp hd
  have := (propagation hp t).1
  have := KW_nn p t
  unfold f A at hs
  unfold excess b
  omega

lemma clip_one (hp : Legal R p) (hd : R.d < t) (ht : t ≤ R.N)
    {i : Arm} (hi : visible R p t i) (hu : ∀ j, visible R p t j → j = i) :
    excess R p t ≤ t - (R.d:ℤ) - Zarm R p t i - Q p t - W p t ∧
    (1 < excess R p t → 1 ≤ m p t) := by
  constructor
  · have h := seen_bound hp hd
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj =>
      (piece_info hd p j).2.1 (fun he => hj (hu j he))),(piece_info hd p i).1 hi] at h
    have := (propagation hp t).1
    unfold f at h
    unfold excess b Zarm eta
    omega
  · intro he
    obtain ⟨q,r,hqr,hq,hr⟩ := large_two hd ht he
    have hs : ∀ u, i.1 ≠ u → 0 < shown R p t u → 1 ≤ m p t := by
      intro u hne h
      exact (missing hp hd h (fun j hj hv => hne ((congrArg Prod.fst (hu j hv)).symm.trans hj))).trans
        (take_term (fun q => count (lost p q t)) (fun _ => count_nn _) u)
    by_cases e : i.1 = q
    · exact hs r (by rw [e]; exact hqr) hr
    · exact hs q e hq

lemma clip_none (hp : Legal R p) (hd : R.d < t) (ht : t ≤ R.N)
    (hn : ∀ i, ¬visible R p t i) :
    excess R p t ≤ 2*(t-(R.d:ℤ)) - A p t - K p t - Q p t - W p t ∧
    (1 < excess R p t → 2 ≤ m p t) := by
  constructor
  · have h := seen_bound hp hd
    rw [sum_eq_zero (fun j _ => (piece_info hd p j).2.1 (hn j))] at h
    have := (propagation hp t).1
    unfold f at h
    unfold excess b
    omega
  · intro he
    obtain ⟨q,r,hqr,hq,hr⟩ := large_two hd ht he
    have hh : count (lost p q t) + count (lost p r t) ≤ m p t :=
      take_two (g:=fun k => count (lost p k t)) (fun _ => count_nn _) hqr
    have := missing hp hd hq (fun j _ => hn j)
    have := missing hp hd hr (fun j _ => hn j)
    omega

end
end Grid
