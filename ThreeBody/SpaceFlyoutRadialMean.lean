module

public import ThreeBody.SpaceFlyoutRadialAngles

/-! # Cancellation of the singular angular rate across impacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
open Complex (I)

lemma cancel_aux (p q z c u b a : ℂ) (h : q*(1-c) = a) (hz : z = c + u*I) :
    (-q*u+(q*c+b)*I)*p + z*(p*(-(q*c+b+a)*I)) = I*b*(1-z)*p := by
  rw [←h,hz]
  linear_combination -(q*u*p)*Complex.I_sq

namespace Frequency
variable (g : Frequency M f)

def eccentric (t : ℝ) : ℂ := g.cosine t + (g.sine t:ℂ)*I
def rotation (t : ℝ) := Complex.exp ((↑(-(g.sine t + g.periodRate*t)) : ℂ)*I)

/-- The phase error in the frame rotating at the limiting mean motion. -/
def average (t : ℝ) := g.eccentric t * g.rotation t
def change (t : ℝ) : ℂ := I * (g.defect t:ℂ) * (1-g.eccentric t) * g.rotation t

lemma eccentric_cont (ht : g.T < t) : ContinuousAt g.eccentric t :=
  (Complex.continuous_ofReal.continuousAt.comp (g.cosine_cont ht.le)).add
    ((Complex.continuous_ofReal.continuousAt.comp (g.sine_cont ht)).mul continuousAt_const)

lemma rotation_cont (ht : g.T < t) : ContinuousAt g.rotation t := by
  have h := ((g.sine_cont ht).add (continuousAt_const (y:=g.periodRate) |>.mul
    (continuousAt_id' (y:=t)))).neg
  exact ((Complex.continuous_ofReal.continuousAt.comp h).mul continuousAt_const).cexp

lemma rotation_norm (t : ℝ) : ‖g.rotation t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma change_cont (ht : g.T < t) : ContinuousAt g.change t :=
  ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
    (g.defect_cont ht.le))).mul (continuousAt_const.sub (g.eccentric_cont ht))).mul
      (g.rotation_cont ht)

lemma average_rate_regular (ht : g.T ≤ t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt g.average (g.change t) t := by
  have hs := g.sine_rate ht ho
  have hh := (g.cosine_rate ht ho).ofReal_comp.add (hs.ofReal_comp.mul_const I)
  have hv := ((hs.add ((hasDerivAt_id' t).const_mul g.periodRate)).neg.ofReal_comp.mul_const I).cexp
  convert! hh.mul hv using 1
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,mul_one]
  have hw : (g.rapid t:ℂ)*(1-g.cosine t) = g.periodRate := by
    exact_mod_cast g.cancellation ho
  exact (cancel_aux (g.rotation t) _ (g.eccentric t) _ (g.sine t) (g.defect t) _ hw rfl).symm

/-- The apparent 1/r poles cancel exactly, including in the limiting
radial case. Both sides of the differentiated identity extend at impact. -/
theorem average_rate (ht : g.T < t) : HasDerivAt g.average (g.change t) t := by
  apply BoundedPair.patch_rate (g:=g.change)
    ((g.eccentric_cont ht).mul (g.rotation_cont ht)) (g.change_cont ht)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht), (g.physical ht.le).isolated]
    with u hu ho
  exact g.average_rate_regular hu.le ho

end Frequency

end RadialPhase
end Tidal

end ThreeBody.Space
