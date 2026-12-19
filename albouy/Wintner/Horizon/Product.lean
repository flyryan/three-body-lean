module

public import Horizon.Approx

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Finset

variable {n : ℕ} {p q : Deck} {f g : ℝ → ℝ}

lemma tiny_sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℝ} (h : ∀ i∈s, Tiny n (u i)) :
    Tiny n (fun t => ∑ i∈s, u i t) := by
  simpa only [Tiny,mul_sum,sum_const_zero] using
    (tendsto_finsetSum (f:=fun i (t:ℝ) => t^n * u i t) (a:=fun _ => (0:ℝ)) s h)

def convolution (p q : Deck) : Deck := fun k =>
  ∑ a ∈ antidiagonal k, p a.1 * q a.2

def square (n : ℕ) := range (n+1) ×ˢ range (n+1)

lemma triangle (n : ℕ) (u : ℕ × ℕ → ℝ) :
    (∑ a ∈ (square n).filter (fun a => a.1+a.2≤n), u a) =
    ∑ k ∈ range (n+1), ∑ a∈antidiagonal k, u a := by
  rw [sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1+a.2,a⟩) (fun b _ => b.2) ?_ ?_
    (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro a ha
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2),
      mem_antidiagonal.mpr rfl⟩
  · rintro ⟨k,i,j⟩ h
    simp only [square,mem_sigma,mem_antidiagonal,mem_filter,mem_product,Finset.mem_range] at h ⊢
    omega
  · rintro ⟨k,a⟩ h
    simp only [mem_sigma,mem_antidiagonal] at h
    simp [h.2]

lemma cut_prod (p q : Deck) (n : ℕ) :
    Tiny n (fun t => cut p n t * cut q n t - cut (convolution p q) n t) := by
  let u : ℕ × ℕ → ℝ → ℝ := fun a t => (p a.1 * q a.2).eval (Real.log t) / t^(a.1+a.2)
  have tiny : Tiny n (fun t => ∑ a ∈ (square n).filter (fun a => ¬a.1+a.2≤n), u a t) :=
    tiny_sum _ (u:=u) fun a h => late (lt_of_not_ge (mem_filter.mp h).2) _
  refine tiny.congr (Eventually.of_forall fun t => ?_)
  have id : (∑ a ∈ (square n).filter (fun a => a.1+a.2≤n), u a t)=cut (convolution p q) n t := by
    rw [triangle n (fun a => u a t)]
    apply sum_congr rfl
    intro k _
    rw [convolution,eval_finsetSum,div_eq_mul_inv,Finset.sum_mul]
    exact sum_congr rfl fun a ha => by dsimp only [u];rw [mem_antidiagonal.mp ha,div_eq_mul_inv]
  have eq : (∑ a ∈ square n,u a t) = cut p n t*cut q n t := by
    simp only [square,sum_product,cut,sum_mul,mul_sum,u,eval_mul,pow_add,div_mul_div_comm]
    rw [sum_comm]
  change _ = _ - _
  rw [←id,←eq]
  exact eq_sub_of_add_eq' (sum_filter_add_sum_filter_not _ _ _)

theorem Fits.mul (a : Fits f p n) (b : Fits g q n) : Fits (fun t => f t * g t) (convolution p q) n := by
  constructor
  · intro k l
    refine natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
    have e := mem_antidiagonal.mp hu
    exact (natDegree_mul_le).trans ((Nat.add_le_add (a.degree u.1 (by omega))
      (b.degree u.2 (by omega))).trans e.le)
  have t := ((a.rem.mul b.value).add (b.rem.mul a.model)).add (cut_prod p q n)
  exact t.congr <| Eventually.of_forall fun x => by dsimp only; ring

end Horizon
