module

public import ThreeBody.SpaceFlyoutShootStrict

/-! # An adverse torque is possible only inside a narrowing angular sector -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

def drive (P : Triple3) := moment (pair P) (Bounds.field mass P) 2

namespace Chosen
variable (g : Chosen p k D f)
include g

lemma signed_rate (ht : 0 ≤ t) : HasDerivAt (signed f) (drive (f t)) t :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).hasFDerivAt.comp_hasDerivAt t
    (BoundedPair.turn_rate g.run.flight (g.future ht) (g.tail.apart ht))

lemma aimed (ht : 0 ≤ t) (hr : 0 < lengthAt f t)
    (hi : 20 * |signed f t| ≤ lengthAt f t) : 0 < drive (f t) := by
  have hx : ‖pair (f t) - lengthAt f t • base‖ ≤ lengthAt f t / 8 :=
    (g.inner_direction ht).trans (by linarith only [hi,hr])
  have hy : ‖jacobi mass f t - (500+p*t) • axis‖ ≤ (500+p*t)/32 :=
    (g.outer_direction ht).trans (by linarith only [g.scale_pos ht])
  obtain ⟨hd,he⟩ := oblique hr (g.scale_pos ht) hx hy
  have hs := g.scale_pos ht
  exact torque_sign (g.tail.apart ht) ((by positivity : 0 < 2/5*lengthAt f t*(500+p*t)).trans hd)
    ((by positivity : 0 < 3/5*lengthAt f t*(500+p*t)).trans he)

lemma cube (ht : 0 ≤ t) : 80*(100+t)^2 ≤ clearance mass 2 f t ^ 3 := by
  have he : (100+t)/2 ≤ clearance mass 2 f t := by
    linarith only [g.room ht,mul_le_mul_of_nonneg_right (pace_min g.fast) ht,ht]
  have hh := mul_le_mul (g.clear ht)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (100+t)/2) he 2) (by positivity) (g.tail.positive ht).le
  linarith only [hh,sq_nonneg (100+t)]

lemma near (ht : 0 ≤ t) (h : lengthAt f t ≤ 20 * |signed f t|) :
    |drive (f t)| ≤ (1/(100+t)^2)*|signed f t| := by
  have hh := BoundedPair.torque_bound mass (g.tail.positive ht) (g.tail.clear ht)
    (show innerRadius (f t) ≤ lengthAt f t from le_rfl)
  apply ((component _ 2).trans hh).trans
  change 2*(1*1)*lengthAt f t ^ 2 / _ ≤ _
  have hp := g.tail.positive ht
  have hv : lengthAt f t < 2 := g.tail.short t ht
  have hf : 0 ≤ lengthAt f t := norm_nonneg _
  have hb : 2*(1*1)*lengthAt f t ^ 2 ≤ 80*|signed f t| := by
    linarith only [mul_le_mul hv.le h hf (by norm_num)]
  apply (div_le_div_of_nonneg_right hb (pow_nonneg hp.le _)).trans
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (g.cube ht) (abs_nonneg (signed f t))]

/-- Uniform one-sided bound, including every possible contact. In
particular, this does not assume that the torque keeps a fixed sign. -/
theorem adverse (ht : 0 ≤ t) :
    -(1/(100+t)^2)*|signed f t| ≤ drive (f t) := by
  rcases le_or_gt (lengthAt f t) (20 * |signed f t|) with h|h
  · rw [neg_mul];exact (abs_le.mp (g.near ht h)).1
  exact (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
    (abs_nonneg _)).trans (g.aimed ht (lt_of_le_of_lt (by positivity) h) h.le).le

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
