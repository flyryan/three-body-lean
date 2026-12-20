module

public import VelocityTriangle.Required

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

namespace Facing

/-- The slow pair and the fast pair are both exchanged by the
    reflection whose normal is the first coordinate direction. -/
def direction (a:ℝ) : Chart := ![-2*a,0,0,0,0]
def opening (K:ℝ) : Chart := ![K,0,0,0,0]
def far (x:Chart) := x 2 + x 0/2
def near (x:Chart) := x 2 - x 0/2
def farX (x:Chart) := far x * along (far x) x
def nearX (x:Chart) := near x * along (near x) x
def fall (x:Chart) := along (far x) x + along (near x) x

def net (a c:ℝ) (x:Chart) : Chart :=
  ![2*c*(nearX x - farX x),0,-a*(farX x+nearX x)-c/(4*x 2^2),
    -(a+c)*fall x * x 3, -(a+c)*fall x * x 4]

lemma norm_direction (p:0<a) : ‖direction a‖=a+a := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity : 0≤a+a)]
    intro i
    fin_cases i <;> simp [direction,Real.norm_eq_abs,abs_of_pos p] <;>linarith
  · have h : ‖-2*a‖ ≤ ‖direction a‖ :=norm_le_pi_norm (direction a) 0
    simp only [Real.norm_eq_abs,neg_mul,abs_neg,
      abs_of_pos (by positivity : 0<2*a)] at h
    linarith

lemma prepare (p:0<a) :
    (-2/9:ℝ) • opening (coefficient a a)=(coefficient a a^2)⁻¹ • direction a := by
  have k:=coeff_pos p p
  have r:=coeff_cube p p
  funext i
  fin_cases i <;>simp [opening,direction]
  field_simp
  linarith

end Facing

end VelocityTriangle
