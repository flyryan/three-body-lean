module

public import ThreeBody.SpatialRadialSafety

/-! # Agreement with the exact radial time on the full Kepler arc -/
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

/-- The comparison clock agrees with the actual time remaining along any
negative-energy radial Kepler contraction or prior expansion. -/
theorem radial_exact (C : Sundman.Arc) (hu : u ∈ Ioo 0 (2*π)) :
    duration C.l ((C.radius u)^2) (-(C.radius u * C.velocity u)) = C.elapsed u := by
  have hr := C.radius_pos hu
  have hl := C.speed
  have he := C.energy hu
  unfold Sundman.Arc.e Sundman.Arc.k at he
  rw [duration,speed,Real.sqrt_sq hr.le,neg_div,mul_div_cancel_left₀ _ hr.ne',
      neg_div,shape,angle,arctan_neg,neg_sq,C.anomaly hu,Sundman.Arc.elapsed]
  have hm := C.momentum hu
  field_simp
  linarith only [congrArg (fun v => v*C.l) hm,congrArg (fun v => v*u) he]

lemma radial_peak (C : Sundman.Arc) :
    duration C.l ((2*C.a)^2) 0 = C.period/2 := by
  rw [duration_rest,Real.sqrt_sq (by have := C.axis; positivity : 0 ≤ 2*C.a),
      C.half_period,C.elapsed_pi]
  ring

end RadialTime

end Horizon

end ThreeBody.Space
