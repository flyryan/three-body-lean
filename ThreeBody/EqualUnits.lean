module

public import ThreeBody.EqualFrame

/-! # Arbitrary common mass and gravitational constant in the shape theorem -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform

structure Units where
  m : ℝ
  G : ℝ
  mass : 0 < m
  grav : 0 < G

namespace Units
variable (U : Units)

def bodies : Masses := ⟨U.m,U.m,U.m,U.G,U.mass,U.mass,U.mass,U.grav⟩
def rate := Real.sqrt (Real.sqrt 2 * U.G * U.m)

lemma rate_pos : 0 < U.rate := by
  have := U.mass
  have := U.grav
  unfold rate
  positivity

lemma rate_sq : U.rate^2 = Real.sqrt 2 * U.G * U.m := by
  have := U.mass
  have := U.grav
  exact Real.sq_sqrt (by positivity)

theorem accel (Q : Bodies E) :
    U.bodies.accel Q = U.rate^2 • reference.accel Q := by
  rw [U.rate_sq]
  simp only [Masses.accel,reference,Outer.bodies,bodies,Prod.smul_mk]
  apply Prod.ext
  · simp only
    match_scalars <;> field_simp
  apply Prod.ext <;> simp only <;> match_scalars <;> field_simp

theorem speed (V : Bodies E) :
    U.bodies.spread (U.rate • V) = U.m * U.rate^2 * reference.spread V := by
  have := U.mass
  simp only [Masses.spread,Masses.relative,Masses.total,reference,Outer.bodies,bodies,
    Prod.smul_fst,Prod.smul_snd,← smul_sub,real_inner_smul_left,real_inner_smul_right]
  field_simp

omit [InnerProductSpace ℝ E] in
theorem potential (Q : Bodies E) :
    U.bodies.binding Q = U.m * U.rate^2 * reference.binding Q := by
  rw [U.rate_sq]
  simp only [Masses.binding,reference,Outer.bodies,bodies]
  simp only [div_eq_mul_inv]
  have h : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination -(U.G*U.m^2*(‖Q.2.1-Q.1‖⁻¹+‖Q.2.2-Q.2.1‖⁻¹+‖Q.2.2-Q.1‖⁻¹)) * h

theorem energy (Q V : Bodies E) :
    U.bodies.energyOf Q (U.rate • V) = U.m * U.rate^2 * reference.energyOf Q V := by
  rw [Masses.energyOf,U.speed,U.potential,Masses.energyOf]
  ring

theorem zero (Q V : Bodies E) :
    U.bodies.energyOf Q V = 0 ↔ reference.energyOf Q (U.rate⁻¹ • V) = 0 := by
  have hh := U.energy Q (U.rate⁻¹ • V)
  rw [smul_inv_smul₀ U.rate_pos.ne'] at hh
  rw [hh,mul_eq_zero,or_iff_right (mul_pos U.mass (sq_pos_of_pos U.rate_pos)).ne']

end Units

end Uniform

end ThreeBody
