module

public import Axis.Representatives

/-! Finite moment interpolation, without any hypothesis that the
abscissae are distinct. Repetitions cancel inside a fiber. -/
@[expose] public section
noncomputable section
namespace Axis
open Finset
variable {ι E : Type} [Field E] {s : Finset ι} {a x : ι → E}

theorem low_moments (h : ∀ n : ℕ, n < s.card → ∑ i ∈ s, a i * x i ^ n = 0)
    (f : E → E) : ∑ i ∈ s, a i * f (x i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing a f with
  | empty => simp
  | @insert k s hs ih =>
    have g : ∀ n : ℕ, n<s.card → ∑ i∈s, (a i*(x i-x k))*x i^n = 0 := by
      intro n lt
      have u := h (n+1) (by simpa [card_insert_of_notMem hs])
      have v := h n (by rw [card_insert_of_notMem hs];omega)
      rw [sum_insert hs,pow_succ] at u
      rw [sum_insert hs] at v
      calc
        _ = ∑ i ∈ s, a i*x i^(n+1) - (∑ i ∈ s, a i*x i^n)*x k := by
          rw [sum_mul,←sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          rw [pow_succ];ring
        _ = 0 := by linear_combination u - x k*v
    let d (y : E) := (f y - f (x k)) / (y-x k)
    have t := ih g d
    have u := h 0 (by simp)
    simp only [pow_zero,mul_one,sum_insert hs] at u
    have e (i : ι) : a i * (x i-x k) * d (x i) =
        a i * f (x i) - a i*f (x k) := by
      dsimp only [d]
      by_cases z : x i = x k
      · rw [z,sub_self,sub_self,mul_zero,zero_mul,sub_self]
      rw [mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr z),mul_sub]
    simp only [e,sum_sub_distrib,←sum_mul] at t
    rw [sum_insert hs]
    linear_combination t + f (x k)*u

theorem different_moments (n : s.Nonempty) (h : Set.InjOn x s) (k : ∀ i∈s, a i≠0)
    (g : ∀ j : ℕ, j<s.card → ∑ i∈s, a i*x i^j=0) : False := by
  classical
  obtain ⟨i,hi⟩ := n
  have p := low_moments g (fun t => if t=x i then 1 else 0)
  rw [sum_eq_single_of_mem i hi] at p
  · simp only [ite_true,mul_one] at p
    exact k i hi p
  intro j hj u
  simp [show x j ≠ x i from fun e => u (h hj hi e)]

end Axis
