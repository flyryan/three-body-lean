import PlaneParameters

/-! Two velocity coordinates. Polar substitution keeps the full
polynomial, even though a particular radial specialization can vanish. -/
namespace Three.ZPlane
noncomputable section
open Polynomial

abbrev UV (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R
namespace UV
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev c : R →+* UV R := MvPolynomial.C
abbrev U : UV R := MvPolynomial.X 0
abbrev V : UV R := MvPolynomial.X 1

def atPair (j : R →+* S) (x y : S) : UV R →+* S :=
  MvPolynomial.eval₂Hom j ![x,y]

lemma at_c (j : R →+* S) (x y : S) (a : R) : atPair j x y (c a)=j a :=
  MvPolynomial.eval₂Hom_C _ _ _
lemma at_u (j : R →+* S) (x y : S) : atPair j x y U=x :=
  MvPolynomial.eval₂Hom_X' _ _ 0
lemma at_v (j : R →+* S) (x y : S) : atPair j x y V=y :=
  MvPolynomial.eval₂Hom_X' _ _ 1

lemma ext {f g : UV R →+* S} (a : ∀ x, f (c x)=g (c x))
    (b : f U=g U) (d : f V=g V) : f=g := by
  apply MvPolynomial.ringHom_ext a
  intro i
  fin_cases i
  · exact b
  · exact d

def polar : UV R →+* R[X][X] := atPair (C.comp C) X (C X*X)
def radial (x r : R) : UV R →+* R[X] := atPair C (C x*X) (C r*X)
def sky (φ : R[X] →+* S) (t : S) : UV R →+* S[X] :=
  atPair (C.comp (φ.comp C)) (C t*X) (C (φ X)* (C t*X))

lemma polar_inj [IsDomain R] : Function.Injective (polar (R:=R)) := by
  let F := FractionRing (UV R)
  let j := algebraMap (UV R) F
  have h : Function.Injective j := IsFractionRing.injective _ _
  let b := eval₂RingHom (j.comp c) (j V/j U)
  let d := eval₂RingHom b (j U)
  have e : d.comp polar=j := by
    apply ext
    · intro x
      simp only [polar,RingHom.comp_apply,at_c,d,b,coe_eval₂RingHom,eval₂_C]
    · simp only [polar,RingHom.comp_apply,at_u,d,coe_eval₂RingHom,eval₂_X]
    · rw [RingHom.comp_apply,polar,at_v,map_mul]
      have n : j U≠0 := (map_ne_zero_iff j h).mpr (MvPolynomial.X_ne_zero _)
      simp only [d,b,coe_eval₂RingHom,eval₂_C,eval₂_X,div_mul_cancel₀ _ n]
  exact Function.Injective.of_comp (f:=d) (show Function.Injective (d.comp polar) by rw [e];exact h)

def changeVar (j : R →+* S) (t : S) : R[X] →+* S[X] :=
  eval₂RingHom (C.comp j) (C t*X)

lemma change_C (j : R →+* S) (t : S) (a) : changeVar j t (C a)=C (j a) :=
  eval₂_C _ _
lemma change_X (j : R →+* S) (t : S) : changeVar j t X=C t*X := eval₂_X _ _

lemma change_coeff (j : R →+* S) (t : S) (p : R[X]) (i) :
    (changeVar j t p).coeff i=j (p.coeff i)*t^i := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    rw [map_add,coeff_add,u,v,coeff_add,map_add,add_mul]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,change_C,map_pow,change_X,mul_pow,
      ←mul_assoc,←map_pow,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · next h => rw [h]
    · rw [map_zero,zero_mul]

lemma sky_eq (φ : R[X] →+* S) (t : S) : sky φ t=(changeVar φ t).comp polar := by
  apply ext
  · intro x
    simp only [polar,sky,RingHom.comp_apply,at_c,change_C]
  · simp only [polar,sky,RingHom.comp_apply,at_u,change_X]
  · simp only [polar,sky,RingHom.comp_apply,at_v,map_mul,change_C,change_X]

lemma sky_coeff (φ : R[X] →+* S) (t : S) (p : UV R) (i) :
    (sky φ t p).coeff i=φ ((polar p).coeff i)*t^i := by
  rw [sky_eq,RingHom.comp_apply,change_coeff]

end UV
end
end Three.ZPlane
