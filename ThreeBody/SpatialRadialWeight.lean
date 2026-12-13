module

public import ThreeBody.SpatialInputFloor
public import ThreeBody.VelocityDeadline

/-! # Dependence of a radial comparison time on the initial expansion rate -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

/-- For negative energy, y is the signed speed of the size divided by √(-2e). -/
def angle (y : ℝ) := π/2 + arctan y

def sensitivity (y : ℝ) := 1 + y*angle y

def shape (y : ℝ) := (1+y^2)*angle y + y

lemma angle_pos (y : ℝ) : 0 < angle y := by
  unfold angle
  linarith only [neg_pi_div_two_lt_arctan y]

lemma sensitivity_pos (y : ℝ) : 0 < sensitivity y := by
  unfold sensitivity
  rcases le_or_gt 0 y with hy|hy
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hy (angle_pos _).le)
  have h := mul_lt_mul_of_neg_left (self_lt_arctan (inv_lt_zero.mpr hy)) hy
  rw [arctan_inv_of_neg hy,mul_inv_cancel₀ hy.ne] at h
  unfold angle
  linarith only [h]

lemma shape_deriv (y : ℝ) : HasDerivAt shape (2*sensitivity y) y := by
  have h := (hasDerivAt_id' y)
  have ha : HasDerivAt angle (1/(1+y^2)) y := (hasDerivAt_arctan y).const_add _
  convert! ((((h.pow 2).const_add 1).mul ha).add h) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  unfold sensitivity
  field_simp
  ring

lemma shape_mono : StrictMono shape :=
  strictMono_of_hasDerivAt_pos shape_deriv (fun y => mul_pos two_pos (sensitivity_pos y))

lemma shape_rest : shape 0 = π/2 := by simp [shape,angle]

lemma lower_atan {u : ℝ} (hu : 0 < u) : u < (1+u^2)*arctan u := by
  let g := fun v : ℝ => (1+v^2)*arctan v - v
  have hd (v : ℝ) : HasDerivAt g (2*v*arctan v) v := by
    have h := hasDerivAt_id' v
    convert! ((((h.pow 2).const_add 1).mul (hasDerivAt_arctan v)).sub h) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    field_simp
    ring
  have hm : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro v hv
    have hp : 0 < v := hv
    rw [(hd v).deriv]
    exact mul_pos (by positivity) (arctan_pos.mpr hp)
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu
  unfold g at this
  rw [arctan_zero] at this
  linarith only [this]

lemma shape_pos (y : ℝ) : 0 < shape y := by
  rcases le_or_gt 0 y with hy|hy
  · exact (show 0 < shape 0 by rw [shape_rest]; positivity).trans_le (shape_mono.monotone hy)
  have h := lower_atan (neg_pos.mpr (inv_lt_zero.mpr hy))
  rw [arctan_neg,arctan_inv_of_neg hy,neg_sq] at h
  have h' := mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero hy.ne)
  unfold shape angle
  rw [show y^2 * (-y⁻¹) = -y by field_simp,
      ← mul_assoc, show y^2 * (1 + y⁻¹ ^ 2) = 1 + y^2 by
        rw [mul_add,mul_one,← mul_pow,mul_inv_cancel₀ hy.ne,one_pow,add_comm]] at h'
  linarith only [h']

end RadialTime

end Horizon

end ThreeBody.Space
