import LineBranchFinal
import Mathlib.RingTheory.Localization.NumDen

/-! Finite values of polynomials in an embedded parameter. -/
namespace Three.LinePolynomial
noncomputable section
open Polynomial LineValue LineChart LineBranch
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {s x : E}
  {i : K →+* E} {j : FieldOf K →+* E} {p : K[X]}


structure Param (i : K →+* E) (s : E) (j : FieldOf K →+* E) : Prop where
  base : ∀ c, j (scalar K c)=i c
  var : j (coordinate K)=s

def polyMap (j : FieldOf K →+* E) := j.comp (put K)

def FiniteAt (i : K →+* E) (s x : E) :=
  ∀ t : K, ∃ P : LineValue.Point K E, P.i=i ∧ Value P s t ∧ x∈P.S

theorem Param.const (m : Param i s j) (b : K) : polyMap j (C b)=i b := m.base b

theorem Param.X (m : Param i s j) : polyMap j Polynomial.X=s := m.var

theorem Param.value (m : Param P.i s j) {t : K} (v : Value P s t) (p : K[X]) :
    Value P (polyMap j p) (p.eval t) := by
  have h : P.i=(polyMap j).comp C := RingHom.ext fun b => (m.const b).symm
  exact LineRing.poly _ h (m.X.symm ▸ v) p

theorem Param.step (m : Param i s j) (p : K[X]) :
    polyMap j p = polyMap j p.divX*s+i (p.coeff 0) := by
  have h := congrArg (polyMap j) (divX_mul_X_add p)
  rw [map_add,map_mul,m.X,m.const] at h
  exact h.symm

theorem cover (j : FieldOf K →+* E) {x : E} (u : x∈j.fieldRange) :
    ∃ p q : K[X], q≠0 ∧ IsRelPrime p q ∧ polyMap j q * x=polyMap j p := by
  obtain ⟨a,rfl⟩ := u
  have v : algebraMap K[X] (FieldOf K) (IsFractionRing.den K[X] a) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (nonZeroDivisors.ne_zero (IsFractionRing.den K[X] a).property)
  refine ⟨_,_,nonZeroDivisors.ne_zero (IsFractionRing.den K[X] a).property,
    IsFractionRing.num_den_reduced K[X] a,?_⟩
  have h := (div_eq_iff v).mp (IsFractionRing.mk'_num_den' K[X] a)
  rw [mul_comm] at h
  exact (congrArg j h |>.trans (map_mul j _ _)).symm

end
end Three.LinePolynomial
