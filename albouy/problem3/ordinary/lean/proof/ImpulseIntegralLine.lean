import ImpulseGeometryFinal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Orthogonal coordinates on a straight line that misses the origin. -/
namespace Three.ImpulseIntegral
noncomputable section
open RealPhase Filter Topology ImpulseGeometry Set MeasureTheory
variable {q v : V ℝ} {σ a r : ℝ}

/-- The inverse square vector with the outgoing sign. -/
def F (w : V ℝ) : V ℝ := (len w)⁻¹ ^ 3 • w

/-- Relative location on the two compactified free paths. -/
def u (q v : V ℝ) (σ r : ℝ) : V ℝ :=
  r^2 • q + (σ*(1-4*r^2)) • v

def k (q v : V ℝ) (σ : ℝ) := (v ⋆₃ q)/(v ⋆₃ v) - 4*σ

def z (q v : V ℝ) (σ a : ℝ) : V ℝ :=
  a • normal v q + (σ + k q v σ * a) • v

lemma line_eq (q v : V ℝ) (σ r : ℝ) : z q v σ (r^2) = u q v σ r := by
  funext i
  simp only [z,u,k,normal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma dot_eq (h : v≠0) (q : V ℝ) (σ a : ℝ) :
    z q v σ a ⋆₃ z q v σ a =
    a^2 * (normal v q ⋆₃ normal v q) + (σ + k q v σ*a)^2 * (v ⋆₃ v) := by
  have hb := ImpulseGeometry.transverse h q
  have hb' := (dot_comm (normal v q) v).trans hb
  simp only [z,dot_add,add_dot,dot_mul,mul_dot,hb,hb']
  ring

lemma z_ne (h : v≠0) (b : normal v q≠0) (hs : σ^2=1) (a : ℝ) :
    z q v σ a ≠ 0 := by
  intro he
  have w := congrArg (fun x => v ⋆₃ x) he
  have y := congrArg (fun x => normal v q ⋆₃ x) he
  have hb := ImpulseGeometry.transverse h q
  have hb' := (dot_comm (normal v q) v).trans hb
  simp only [z,dot_add,dot_mul,hb,hb',mul_zero,add_zero,zero_add,dot_zero] at w y
  have ha := (mul_eq_zero.mp y).resolve_right (self_ne b)
  have hσ := (mul_eq_zero.mp w).resolve_right (self_ne h)
  simp only [ha,mul_zero,add_zero] at hσ
  simp [hσ] at hs

lemma u_ne (h : v≠0) (b : normal v q≠0) (hs : σ^2=1) (r : ℝ) :
    u q v σ r ≠ 0 := by rw [← line_eq]; exact z_ne h b hs _

end
end Three.ImpulseIntegral
