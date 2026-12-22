import VelocityPolar

namespace Three.ZPlane.UV
noncomputable section
open Polynomial
variable {K E : Type*} [Field K] [Field E]
  {φ : K[X] →+* E} {t : E} (w : Parameter φ) (nt : t≠0)

lemma change_le {R : Type*} [CommRing R] (j : R →+* E) (t : E) (p : R[X]) :
    (changeVar j t p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i h
  rw [change_coeff,coeff_eq_zero_of_natDegree_lt h,map_zero,zero_mul]

lemma radial_degree {x : K} (nx : x≠0) (r : K) (p : UV K) :
    (radial x r p).natDegree ≤ (polar p).natDegree := by
  have h : radial x r=(changeVar (evalRingHom (r/x)) x).comp polar := by
    apply ext
    · intro y;simp [radial,polar,at_c,change_C]
    · simp only [radial,polar,at_u,RingHom.comp_apply,change_X]
    · simp only [radial,polar,at_v,RingHom.comp_apply,map_mul,change_X,change_C,
        coe_evalRingHom,eval_X]
      rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ nx]
  rw [h,RingHom.comp_apply]
  exact change_le _ _ _

def initial (p : UV K) := atPair (RingHom.id K) 0 0 p

lemma sky_zero (φ : K[X] →+* E) (t : E) (p : UV K) :
    (sky φ t p).coeff 0=φ (C (initial p)) := by
  have h : (evalRingHom 0).comp (sky φ t)=(φ.comp C).comp (atPair (RingHom.id K) 0 0) := by
    apply ext
    · intro x;simp [sky,at_c]
    · simp [sky,at_u]
    · simp [sky,at_v]
  have g := DFunLike.congr_fun h p
  simpa only [RingHom.comp_apply,coe_evalRingHom,←coeff_zero_eq_eval_zero,initial] using g

include w nt

lemma sky_injective : Function.Injective (sky φ t) := by
  intro p q e
  apply polar_inj
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  have h : (sky φ t p).coeff i=(sky φ t q).coeff i := by rw [e]
  rw [sky_coeff,sky_coeff] at h
  exact w.inj (mul_right_cancel₀ (pow_ne_zero i nt) h)

lemma sky_degree (p : UV K) : (sky φ t p).natDegree=(polar p).natDegree := by
  by_cases h : p=0
  · simp [h]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [sky_eq,RingHom.comp_apply]
    exact change_le _ _ _
  rw [sky_coeff,coeff_natDegree]
  exact mul_ne_zero ((map_ne_zero_iff _ w.inj).mpr
    (leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ polar_inj).mpr h))) (pow_ne_zero _ nt)

lemma sky_constant {p} (h : (sky φ t p).natDegree=0) : p=c (initial p) := by
  apply sky_injective w nt
  rw [eq_C_of_natDegree_eq_zero h,sky_zero,sky,at_c];rfl

lemma sky_scalar {p y} (h : sky φ t p=C y) : p=c (initial p) :=
  sky_constant w nt (by rw [h,natDegree_C])

end
end Three.ZPlane.UV
