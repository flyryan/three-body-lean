module

public import ThreeBody.SpatialAverageRadial

/-! # The signed coefficient for vanishing limiting angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open RadialPhase (Clock Close repeat_line)

def coefficient (M : Masses) (a : ℝ) (W d : E) :=
  (-(15:ℝ)/4 * M.G * M.m₁ * a^2 * ⟪W,d⟫ / ‖W‖^5) • moment d W

lemma coefficient_eq (M : Masses) (a : ℝ) (W d : E) :
    coefficient M a W d = -((1/2:ℝ) • ((5/2*a^2) • leading M W d)) := by
  rw [coefficient,leading,smul_smul,smul_smul,←neg_smul]
  congr 1
  ring

def Oblique (W d : E) : Prop := ⟪W,d⟫ ≠ 0 ∧ moment d W ≠ 0

lemma nonzero (M : Masses) (ha : 0 < a) (hw : 0 < ‖W‖) :
    coefficient M a W d ≠ 0 ↔ Oblique W d := by
  rw [coefficient,Oblique]
  simp [smul_eq_zero,div_eq_zero_iff,M.grav.ne',M.h₁.ne',ha.ne',hw.ne']

/-- Vanishing limiting spin has an explicit signed next term. -/
theorem singular (H : Flight M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0))
    (hw : 0 < ‖W‖) (hW : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W))
    (hl : 0 < l) (hx : Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) l θ t • d)) :
    Tendsto (fun t => t^2 • BoundedPair.turn f t) atTop (𝓝 (coefficient M (gm M/l^2) W d)) := by
  obtain ⟨P,hb,hp⟩ := radial_mean M W d θ hl
  have he := expansion H h (repeat_line (gm_pos M) hl hx) hw hW
  have ha := averaged hz hb (regular_tail H h) he hp
  rw [coefficient_eq]
  simpa only [zero_sub,smul_neg,neg_neg] using ha.neg

theorem from_clock (g : Clock M f) (hw : 0 < ‖W‖)
    (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) (hd : ‖d‖ = 1)
    (hx : Scattering.Tracks 2 (fun t => pair (f t)) (fun t => lengthAt f t • d)) :
    Tendsto (fun t => t^2 • BoundedPair.turn f t) atTop (𝓝 (coefficient M g.axis W d)) :=
  singular g.law g.tail.outcome g.zero hw (g.outer_ray hW) g.positive (g.estimate.attach hd hx)

end Tidal.Average

end ThreeBody.Space
