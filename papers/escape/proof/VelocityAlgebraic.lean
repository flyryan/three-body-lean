import VelocitySolution
import Mathlib.RingTheory.Nullstellensatz

/-! Zariski's lemma turns maximality into separate equations on
the velocity components. We state the conclusion with explicit
ring maps rather than relying on a default field embedding. -/
namespace Three.ZPlane
noncomputable section
open UV Polynomial
variable {k K E : Type*} [Field k] [Field K] [Field E]

def AlgebraicOver (j : K →+* E) (z : E) : Prop :=
  ∃ p : K[X], p≠0 ∧ eval₂ j z p=0

lemma UV.algebraic {σ : UV K →+* E} (h : (RingHom.ker σ).IsMaximal) (a : UV K) :
    AlgebraicOver (σ.comp c) (σ a) := by
  let I := RingHom.ker σ
  let : I.IsMaximal := h
  let : Field (UV K ⧸ I) := Ideal.Quotient.field I
  have : Algebra.IsAlgebraic K (UV K ⧸ I) := by
    rw [Algebra.isAlgebraic_iff_isIntegral,←algebraMap_isIntegral_iff]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  obtain ⟨p,n,z⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=K) (Ideal.Quotient.mk I a)
  let ψ := Ideal.Quotient.lift I σ (fun _ g => g)
  rw [aeval_def] at z
  have b := congrArg ψ z
  rw [hom_eval₂,map_zero] at b
  exact ⟨p,n,b⟩

lemma derivative_eval {j : K →+* E} {D : E → E} (d : Law D)
    (b : ∀ a, D (j a)=0) (x : E) (p : K[X]) :
    D (eval₂ j x p)=eval₂ j x (derivative p)*D x := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C,b,derivative_C,eval₂_zero,zero_mul]
  | add p q h k => rw [eval₂_add,d.add,h,k,map_add,eval₂_add,add_mul]
  | monomial n a h =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,mul_one,eval₂_mul,prodD d,h,
      eval₂_add]
    simp only [eval₂_mul,eval₂_X];ring

lemma AlgebraicOver.fixed [CharZero K] {j : K →+* E} {x} (a : AlgebraicOver j x)
    {D : E → E} (d : Law D) (b : ∀ v, D (j v)=0) : D x=0 := by
  by_contra n
  obtain ⟨p,h,e⟩ := a
  induction z : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    have p0 : p.natDegree≠0 := by
      intro w
      rw [eq_C_of_natDegree_eq_zero w,eval₂_C,map_eq_zero_iff j j.injective] at e
      exact h (by rw [eq_C_of_natDegree_eq_zero w,e,map_zero])
    have u := derivative_eval d b x p
    rw [e,d.zero] at u
    have q := (mul_eq_zero.mp u.symm).resolve_right n
    have t := natDegree_derivative_lt p0
    have r : derivative p≠0 := fun y => p0 (derivative_eq_zero.mp y)
    exact ih _ (t.trans_eq z) (derivative p) r q rfl

namespace Body
variable [CharZero K] {ι : k →+* K} {P : Body K} {σ : UV K →+* E} {F : E → E}

theorem Solution.gap (M : P.Model ι.range) (s : P.Solution ι.range σ F) :
    Function.Injective σ ∨
      (AlgebraicOver (σ.comp c) (σ U) ∧ AlgebraicOver (σ.comp c) (σ UV.V)) :=
  (s.dichotomy M).imp_right fun m => ⟨UV.algebraic m U,UV.algebraic m UV.V⟩

end Body
end
end Three.ZPlane
