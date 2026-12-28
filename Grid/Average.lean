module
public import Grid.Game
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
open Finset
namespace Grid
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

lemma fold_low (n k : ℕ) (hk : 2*k ≤ n) :
    count (univ.filter (fun i : Fin n => fold n i < k)) = 2*k := by
  have hi : count (univ.filter (fun i : Fin n => ¬fold n i < k)) =
      count (Ico k (n-k)) := by
    unfold count
    apply congrArg (Nat.cast : ℕ → ℤ)
    apply card_bij (fun i _ => i.val)
    · intro i hi; have h := (mem_filter.mp hi).2; rw [mem_Ico]; unfold fold at h; omega
    · exact fun _ _ _ _ h => Fin.ext h
    · intro b hb
      rw [mem_Ico] at hb
      refine ⟨⟨b,by omega⟩,?_,rfl⟩
      apply mem_filter.mpr
      exact ⟨mem_univ _, by unfold fold; dsimp; omega⟩
  have h := count_split univ (fun i : Fin n => fold n i < k)
  rw [hi] at h
  simp only [count, Nat.card_Ico, card_univ, Fintype.card_fin] at h ⊢
  omega

lemma layers {α : Type} [Fintype α] (f : α → ℕ) (m : ℕ) (hm : ∀ x, f x ≤ m)
    (g : ℕ → ℤ) (hg : g 0 = 0) :
    ∑ x, g (f x) = ∑ k ∈ range m, (g (k+1) - g k) *
      (count (univ : Finset α) - count (univ.filter fun x => f x < k+1)) := by
  have hp : ∀ y ≤ m, g y = ∑ k ∈ range m, if ¬y < k+1 then g (k+1)-g k else 0 := by
    intro y hy
    rw [← sum_filter]
    have he : (range m).filter (fun k => ¬ y < k+1) = range y := by
      ext i; simp only [mem_filter,mem_range]; omega
    rw [he,sum_range_sub,hg,sub_zero]
  calc
    _ = ∑ x, ∑ k ∈ range m, if ¬f x < k+1 then g (k+1)-g k else 0 :=
      sum_congr rfl (fun x _ => hp _ (hm x))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro k _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have h := count_split univ (fun x => f x < k+1)
      rw [show count (univ : Finset α) - count (univ.filter fun x => f x < k+1) =
        count (univ.filter fun x => ¬ f x < k+1) by omega,mul_comm]
      rfl

lemma product_count {α β : Type} (s : Finset α) (t : Finset β) :
    count (s ×ˢ t) = count s * count t := by simp [count]

lemma fold_moment (n m : ℕ) (hm : 2*m ≤ n) (hn : n ≤ 2*m+1) (i : Source n → Fin n)
    (hi : i = Prod.fst ∨ i = Prod.snd) :
    (∑ x, (fold n (i x) : ℤ)) = n * ((m:ℤ)*n-m*(m+1:ℤ)) := by
  rw [layers (fun x => fold n (i x)) m (by intro x; unfold fold; omega)
    (fun k => (k:ℤ)) (by simp)]
  have hc : ∀ k ∈ range m, count (univ.filter fun x => fold n (i x) < k+1) =
      2*((k:ℤ)+1)*n := by
    intro k hk
    rw [mem_range] at hk
    let s := univ.filter (fun j : Fin n => fold n j < k+1)
    have hs : count s = 2*((k:ℤ)+1) := by
      rw [show s = _ from rfl,fold_low n (k+1) (by omega),Nat.cast_succ]
    rcases hi with rfl|rfl
    · have e : (univ.filter fun x : Source n => fold n x.1 < k+1) =
          s ×ˢ (univ : Finset (Fin n)) := by ext; simp [s]
      rw [e,product_count,hs]; simp [count]
    · have e : (univ.filter fun x : Source n => fold n x.2 < k+1) =
          (univ : Finset (Fin n)) ×ˢ s := by ext; simp [s]
      rw [e,product_count,hs,mul_comm]; simp [count]
  have eq : ∑ k ∈ range m, ((↑(k+1):ℤ)-k) *
      (count (univ : Finset (Source n)) - count (univ.filter fun x => fold n (i x) < k+1)) =
      ∑ k ∈ range m, ((n:ℤ)*n-2*((k:ℤ)+1)*n) := by
    apply sum_congr rfl
    intro k hk
    rw [hc k hk]
    simp [count,Source]
  rw [eq,sum_sub_distrib,sum_const,← sum_mul,← mul_sum,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul, mul_add (2:ℤ),twice_sum]
  ring

lemma max_moment (n m : ℕ) (hm : 2*m ≤ n) (hn : n ≤ 2*m+1) :
    3*(∑ x : Source n, ((sourceBoard x).b:ℤ)^2) =
    3*(m:ℤ)^2*n^2 - 6*(m:ℤ)^2*(m+1)^2 + 2*m*(m+1:ℤ)*(2*m+1) := by
  let f (x : Source n) := (sourceBoard x).b
  have h : ∀ x, f x ≤ m := by
    intro x
    simp only [f,sourceBoard,fold]; omega
  rw [layers f m h (fun k => (k:ℤ)^2) (by simp)]
  have hc : ∀ k ∈ range m, count (univ.filter fun x => f x < k+1) =
      (2*((k:ℤ)+1))^2 := by
    intro k hk
    rw [mem_range] at hk
    let s := univ.filter (fun j : Fin n => fold n j < k+1)
    have he : (univ.filter fun x => f x < k+1) = s ×ˢ s := by
      ext; simp [s,f,sourceBoard]
    rw [he,product_count,show count s = 2*((k:ℤ)+1) by
      unfold s; rw [fold_low n (k+1) (by omega),Nat.cast_succ],pow_two]
  let g (k : ℕ) := 3*(k:ℤ)^2*n^2 - 6*(k:ℤ)^2*(k+1)^2 + 2*k*(k+1:ℤ)*(2*k+1)
  rw [mul_sum]
  refine Eq.trans (b := ∑ k ∈ range m, (g (k+1)-g k)) ?_ ?_
  · apply sum_congr rfl
    intro k hk
    rw [hc k hk]
    simp only [g,Source,count,card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_succ,Nat.cast_mul]
    ring
  · rw [sum_range_sub,show g 0 = 0 by simp [g],sub_zero]

lemma base_average {n : ℕ} (hn : 2 ≤ n) :
    let s := ∑ x : Source n, (sourceBoard x).B
    5*(n:ℤ)^4-16*(n:ℤ)^3 ≤ 8*s ∧ 8*s ≤ 5*(n:ℤ)^4 := by
  let m := n/2
  have hm : 2*m ≤ n := by unfold m; omega
  have hu : n ≤ 2*m+1 := by unfold m; omega
  have hx := fold_moment n m hm hu Prod.fst (Or.inl rfl)
  have hy := fold_moment n m hm hu Prod.snd (Or.inr rfl)
  have hz := max_moment n m hm hu
  have hb : ∀ x : Source n, (sourceBoard x).B =
      (n:ℤ)*(n-1:ℤ) - n*((fold n x.1:ℤ)+fold n x.2) + ((sourceBoard x).b:ℤ)^2 := by
    intro x
    let R := sourceBoard x
    have hs := source_n x
    change R.n = n at hs
    have he : (fold n x.1:ℤ)+fold n x.2 = (R.a:ℤ)+R.b := by
      simp only [R,sourceBoard]; omega
    rw [he]
    change R.B = _ - _ + (R.b:ℤ)^2
    unfold Board.B
    rw [hs,show (R.d:ℤ) = n-1-(R.a:ℤ) by unfold Board.n Board.N at hs; omega,
      show (R.c:ℤ) = n-1-(R.b:ℤ) by
        unfold Board.n Board.N at hs; have := R.square; omega]
    ring
  dsimp only
  simp_rw [hb]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,← mul_sum,sum_add_distrib,hx,hy,
    nsmul_eq_mul,card_univ]
  have hs : (Fintype.card (Source n):ℤ) = (n:ℤ)^2 := by simp [Source,pow_two]
  rw [hs]
  have ht : (n:ℤ) = 2*m ∨ (n:ℤ) = 2*m+1 := by omega
  have hm1 : (1:ℤ) ≤ m := by unfold m; omega
  have hm2 := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 1) hm1
  have hm3 := mul_le_mul_of_nonneg_left hm2 (show (0:ℤ) ≤ m by omega)
  rcases ht with ht|ht <;> rw [ht] at hz ⊢ <;> constructor <;>
    linarith only [hz,hm1,hm2,hm3]

end
end Grid
