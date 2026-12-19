module

public import Tilt.Local
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! A point on the normalization has algebraic residue over the ground field. -/
@[expose] public section
noncomputable section
namespace Tilt.Place
open Polynomial

variable {F B A : Type} [Field F] [Field B] [CommRing A] [Algebra B[X] A]
  {P : Place F} {c : A →+* F} {b : B →+* F}

structure Origin (P : Place F) (c : A →+* F) (b : B →+* F) [Algebra B[X] A] : Prop
    extends P.Local c where
  coord : ∀ z, c (algebraMap B[X] A (C z)) = b z
  van : P.At (c (algebraMap B[X] A X)) 0 0

namespace Origin

theorem incl (h : P.Origin c b) (z : B) : b z ∈ P.O :=
  h.coord z ▸ h.inside _

def baseMap (h : P.Origin c b) : B →+* P.k :=
  P.specialize b h.incl

def reduce (h : P.Origin c b) : A →+* P.k :=
  P.red.comp (c.codRestrict P.O h.inside)

theorem reduces (h : P.Origin c b) (x : A) : P.At (c x) 0 (h.reduce x) :=
  P.coeff (h.inside _)

theorem commutes (h : P.Origin c b) :
    h.baseMap.comp (evalRingHom 0) = h.reduce.comp (algebraMap B[X] A) := by
  apply Polynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, coe_evalRingHom, eval_C]
    exact (P.specialized b h.incl z).eq (h.reduces _) (h.coord z).symm
  · simp only [RingHom.comp_apply, coe_evalRingHom, eval_X, map_zero]
    exact h.van.unique (h.reduces _)

variable [CharZero B] [Algebra.IsIntegral B[X] A]

theorem separable (h : P.Origin c b) (x : P.O) :
    ∃ p : B[X], p.eval₂ h.baseMap (P.red x) = 0 ∧
        (derivative p).eval₂ h.baseMap (P.red x) ≠ 0 := by
  let := h.baseMap.toAlgebra
  have hi (a : A) : IsIntegral B (h.reduce a) :=
    IsIntegral.map_of_comp_eq (evalRingHom 0) h.reduce h.commutes
      (Algebra.IsIntegral.isIntegral a)
  obtain ⟨a,u,eq,hu,hm⟩ := h.fraction x x.property
  have hz := (h.reduces u).unit hu hm
  have hx : P.red x * h.reduce u = h.reduce a := ((P.basic x).smul (h.reduces u)).eq
      (h.reduces a) eq
  have g : IsIntegral B (P.red x) := by
    rw [(eq_div_iff hz).mpr hx, div_eq_mul_inv]
    exact (hi a).mul (hi u).inv
  have f := minpoly.aeval B (P.red x)
  exact ⟨_, f, (minpoly.irreducible g).separable.aeval_derivative_ne_zero f⟩

end Origin
end Tilt.Place
