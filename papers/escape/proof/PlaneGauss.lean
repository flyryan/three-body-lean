import PlaneCartesian
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Primitive representatives and divisibility over a larger field. -/
namespace Three.ZPlane
noncomputable section
open Polynomial IsLocalization nonZeroDivisors
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  {φ : R →+* K} (h : Function.Injective φ)

def fraction (h : Function.Injective φ) : FractionRing R →+* K := IsFractionRing.lift h
include h

lemma fraction.of (r) : fraction h (algebraMap R (FractionRing R) r)=φ r :=
  IsFractionRing.lift_algebraMap h r

lemma fraction.map (p : R[X]) :
    Polynomial.map (fraction h) (Polynomial.map (algebraMap R (FractionRing R)) p)=
      Polynomial.map φ p := by
  rw [Polynomial.map_map,show (fraction h).comp (algebraMap R (FractionRing R))=φ by
    ext r;exact fraction.of h r]

variable [NormalizedGCDMonoid R]

lemma fraction.back {p q : R[X]} (s : p.IsPrimitive)
    (d : Polynomial.map φ p∣Polynomial.map φ q) : p∣q := by
  rw [←fraction.map h,←fraction.map h,map_dvd_map'] at d
  exact s.dvd_of_fraction_map_dvd_fraction_map d

lemma fraction.clear {p : K[X]} (n : p≠0)
    (r : ∀ i, p.coeff i∈(fraction h).range) :
    ∃ (a : K) (f : R[X]), a≠0 ∧ f.IsPrimitive ∧ Polynomial.map φ f=C a*p := by
  obtain ⟨u,hu⟩ := (mem_map_range _).mpr r
  change Polynomial.map (fraction h) u=p at hu
  let f := integerNormalization R⁰ u
  obtain ⟨b,hb,eq⟩ := integerNormalization_spec R⁰ u
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at eq
  have e := congrArg (Polynomial.map (fraction h)) eq
  rw [fraction.map,Polynomial.map_mul,map_C,hu,fraction.of] at e
  change Polynomial.map φ f=C (φ b)*p at e
  rw [f.eq_C_content_mul_primPart,Polynomial.map_mul,map_C] at e
  have nz : φ b≠0 := (map_ne_zero_iff _ h).mpr (nonZeroDivisors.ne_zero hb)
  have nc : φ f.content≠0 := by
    intro z
    have k := mul_ne_zero (C_ne_zero.mpr nz) n
    rw [←e,z,map_zero,zero_mul] at k
    exact k rfl
  refine ⟨(φ f.content)⁻¹*φ b,f.primPart,mul_ne_zero (inv_ne_zero nc) nz,
    f.isPrimitive_primPart,?_⟩
  rw [map_mul,mul_assoc,←e,←mul_assoc,←map_mul,inv_mul_cancel₀ nc,map_one,one_mul]

end
end Three.ZPlane
