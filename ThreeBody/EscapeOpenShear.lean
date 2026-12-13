module

public import ThreeBody.EscapeOpenRatio

/-! # An arbitrary planar shear with compensating velocity at fixed angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace ShapePatch
variable {P : Start} {x u y v c : ℂ} {s : Space3}

open Projection

/-- Move the outer vector by c times the base. The inner velocity absorbs
the corresponding angular momentum variation. -/
def moved (P : Start) (c : ℂ) := outerGap P.1 + c * leftGap P.1
def corrected (P : Start) (c : ℂ) :=
  leftGap P.2 - (4/3:ℝ) • (conj c * outerGap P.2)

def family (P : Start) (a b : ℝ) (c : ℂ) : Start :=
  (assemble a (leftGap P.1) (moved P c),assemble b (corrected P c) (outerGap P.2))

lemma shear_spin (x u y v c : ℂ) :
    cross x (u - (4/3:ℝ) • (conj c * v))/2 + 2/3 * cross (y+c*x) v =
    cross x u/2 + 2/3 * cross y v := by
  simp only [cross,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,smul_eq_mul]
  ring

lemma restore_one (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hp : P ∈ surface M E) :
    family P 1 1 0 = P := by
  simp only [family,moved,corrected,map_zero,zero_mul,add_zero,smul_zero,sub_zero]
  exact Prod.ext (from_gaps (center_zero h₂ h₃ hp.2.1))
    (from_gaps (center_zero h₂ h₃ hp.2.2.1))

lemma momentum_zero (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hp : P ∈ surface M E) :
    cross (leftGap P.1) (leftGap P.2)/2 + 2/3 * cross (outerGap P.1) (outerGap P.2) = 0 := by
  have hh := hp.2.2.2.2 1 Complex.I
  have hu := from_gaps (center_zero h₂ h₃ hp.2.1)
  have hv := from_gaps (center_zero h₂ h₃ hp.2.2.1)
  rw [← hu,← hv,angular_value h₂ h₃] at hh
  have hm := M.h₁
  rw [show cross 1 Complex.I = 1 by simp [cross]] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

lemma angular (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (hp : P ∈ surface M E) (a b : ℝ) (c i j : ℂ) :
    M.angular (family P a b c).1 (family P a b c).2 i j = 0 := by
  rw [family,moved,corrected,angular_value h₂ h₃,shear_spin,momentum_zero h₂ h₃ hp,mul_zero]

lemma energy_uniform (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (ha : 0 < a) (P : Start) (c : ℂ) :
    M.energyOf (family P a (√(a⁻¹)) c).1 (family P a (√(a⁻¹)) c).2 =
      M.energyOf (family P 1 1 c).1 (family P 1 1 c).2 / a := by
  have hb : 0 < √(a⁻¹) := by positivity
  have hh : (√(a⁻¹))^2 = a⁻¹ := by rw [sq_sqrt (by positivity)]
  rw [family,family,Masses.energyOf,Masses.energyOf,kinetic_eq h₂ h₃ hb,
    kinetic_eq h₂ h₃ zero_lt_one,binding_eq h₂ h₃ ha,binding_eq h₂ h₃ zero_lt_one,hh]
  ring

def factor (M : Masses) (E : ℝ) (P : Start) (c : ℂ) :=
  M.energyOf (family P 1 1 c).1 (family P 1 1 c).2 / E

def vary (M : Masses) (E : ℝ) (P : Start) (c : ℂ) :=
  family P (factor M E P c) (√((factor M E P c)⁻¹)) c

lemma factor_zero (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (hE : E < 0) (hp : P ∈ surface M E) : factor M E P 0 = 1 := by
  rw [factor,restore_one h₂ h₃ hp,hp.2.2.2.1,div_self hE.ne]

lemma vary_zero (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (hE : E < 0) (hp : P ∈ surface M E) : vary M E P 0 = P := by
  rw [vary,factor_zero h₂ h₃ hE hp,inv_one,sqrt_one,restore_one h₂ h₃ hp]

lemma vary_energy (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (ha : 0 < factor M E P c) :
    M.energyOf (vary M E P c).1 (vary M E P c).2 = E := by
  rw [vary,energy_uniform h₂ h₃ ha,div_eq_iff ha.ne',factor,mul_div_cancel₀]
  exact (div_ne_zero_iff.mp ha.ne').2

end ShapePatch

end ThreeBody.Release.Escape
