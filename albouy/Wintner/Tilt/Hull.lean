module

public import Tilt.Model

/-! Extending a derivation to algebraic coefficients preserves polynomial bounds. -/
@[expose] public section
noncomputable section
namespace Tilt
open Polynomial

variable {F : Type} [Field F] (L : Type) [Field L] [Algebra L F]

abbrev hull (v : F) := Algebra.adjoin (algebraicClosure L F) ({v} : Set F)

variable {L} {D : Derivation ℤ F F} {x v : F}

theorem capped (v : F) (hx : x ∈ algebraicClosure L F) : x ∈ hull L v :=
  (hull L v).algebraMap_mem ⟨x,hx⟩

theorem middle (v : F) (x : L) : algebraMap L F x ∈ hull L v :=
  capped v ((algebraicClosure L F).algebraMap_mem x)

theorem alg_eval (h : x ∈ algebraicClosure L F) (p : L[X]) :
    aeval x p ∈ algebraicClosure L F := by
  let A := algebraicClosure L F
  have eq := aeval_algHom_apply A.val (⟨x,h⟩ : A) p
  exact (show aeval x p = A.val _ from eq).symm ▸
    (aeval (⟨x,h⟩ : A) p).property

theorem chain_mem (h : x ∈ algebraicClosure L F)
    (hb : ∀ t : L, D (algebraMap L F t) ∈ hull L v) (p : L[X]) :
    D (aeval x p) - aeval x (derivative p) * D x ∈ hull L v := by
  let U := hull L v
  induction p using Polynomial.induction_on with
  | C u => simpa only [aeval_C,derivative_C,map_zero,zero_mul,sub_zero] using hb u
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact U.add_mem hp hq
  | monomial n u ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C u * X ^ n = p at *
    rw [map_mul, aeval_X, D.leibniz, smul_eq_mul, smul_eq_mul, derivative_mul,
      derivative_X, mul_one, map_add, map_mul, aeval_X]
    convert U.mul_mem (capped v h) ih using 1
    ring

theorem alg_deriv [CharZero L] (hb : ∀ t : L, D (algebraMap L F t) ∈ hull L v)
    (h : x ∈ algebraicClosure L F) : D x ∈ hull L v := by
  have he := minpoly.aeval L x
  have hz := (minpoly.irreducible (mem_algebraicClosure_iff.mp h).isIntegral).separable
    |>.aeval_derivative_ne_zero he
  have g := chain_mem h hb (minpoly L x)
  rw [he,map_zero,zero_sub] at g
  have a := (hull L v).mul_mem (capped v ((algebraicClosure L F).inv_mem
    (alg_eval h (derivative (minpoly L x))))) ((hull L v).neg_mem g)
  rwa [neg_neg,inv_mul_cancel_left₀ hz] at a

theorem hull_deriv [CharZero L] (hb : ∀ t : L, D (algebraMap L F t) ∈ hull L v)
    (hv : D v ∈ hull L v) (h : x ∈ hull L v) : D x ∈ hull L v := by
  let U := hull L v
  induction h using Algebra.adjoin_induction with
  | mem x hx => obtain rfl : x = v := hx; exact hv
  | algebraMap a => exact alg_deriv hb a.property
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact U.add_mem (U.mul_mem hx dy) (U.mul_mem hy dx)

theorem alg_of_recip (hv : v ≠ 0) (h : v⁻¹ ∈ hull L v) : v ∈ algebraicClosure L F := by
  let H := algebraicClosure L F
  rw [hull,Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := h
  change aeval v p = v⁻¹ at hp
  have g : IsAlgebraic H v := by
    refine ⟨X*p-1,fun he => ?_,?_⟩
    · have := congrArg (eval (0 : H)) he
      simp at this
    · rw [map_sub,map_mul,aeval_X,hp,mul_inv_cancel₀ hv,map_one,sub_self]
  exact mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic_iff L H).mpr g)

end Tilt
