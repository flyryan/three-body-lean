module

public import ThreeBody.EscapeGreat

/-! # Converting a uniform Jacobi inequality to a spherical neighborhood -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace
variable {x y : ℂ} {p q : Space3} {δ ε : ℝ}

theorem near_iff (h : 0 < sizeSq x y) :
    (∃ p ∈ circle, InnerProductGeometry.angle (shape x y) p < ε) ↔
    arcsin |shape x y 1| < ε := by
  have ha := closest_angle (shape_unit h)
  constructor
  · rintro ⟨p,hp,he⟩
    exact (ha.2 ⟨p,hp,rfl⟩).trans_lt he
  · intro he
    obtain ⟨p,hp,hq⟩ := ha.1
    exact ⟨p,hp,hq.trans_lt he⟩

theorem close_angle (h : CloseToCircle (sin (min ε (π/2))) x y) (hε : 0 < ε) :
    ‖shape x y‖ = 1 ∧ ∃ p ∈ circle, InnerProductGeometry.angle (shape x y) p < ε := by
  refine ⟨shape_unit h.size,(near_iff h.size).2 ?_⟩
  have hp : 0 < min ε (π/2) := lt_min hε (by positivity)
  have hlt := arcsin_lt_arcsin (by linarith only [abs_nonneg (shape x y 1)] :
    -1 ≤ |shape x y 1|) ((close_iff h.size).mp h) (sin_le_one _)
  rw [arcsin_sin (by linarith only [hp,pi_pos]) (min_le_right _ _)] at hlt
  exact hlt.trans_le (min_le_left _ _)

theorem near_circle (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {x y : ℂ}, CloseToCircle δ x y →
      ‖shape x y‖ = 1 ∧ ∃ p ∈ circle, InnerProductGeometry.angle (shape x y) p < ε := by
  exact ⟨sin (min ε (π/2)),sin_pos_of_pos_of_lt_pi (lt_min hε (by positivity))
    ((min_le_right _ _).trans_lt (by linarith only [pi_pos])),fun h => close_angle h hε⟩

end ThreeBody.Release.Escape
