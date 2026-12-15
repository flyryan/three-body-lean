module

public import ThreeBody.SpaceFlyoutKickPrimitives

/-! # A two-term approximation with explicit launch value -/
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

open RadialPhase (instant outside)
variable {R u F W j' : ℝ}
namespace Kick

def main (p R : ℝ) :=
  9/10/p*((1+3/(500*p^2))/2/R^2-1/p^2/R^3)

/-- Rational for rational p. The p²/500⁴ term records the second
primitive at the initial apocenter. -/
def candidate (p : ℝ) :=
  9/5000000*(1+1/(500*p^2)) + 6/25*p^2/500^4

def balance (p : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  signed f t + main p (rho mass f t) +
    3/25 * (A f t / rho mass f t^3 + 3*p*B₂ f t / rho mass f t^4)

lemma balance_zero (g : Chosen p k D f) :
    balance p f 0 * p = k*p + candidate p := by
  have hp := zero_lt_one.trans_le g.fast
  obtain ⟨_,hk,ha,hb⟩ := g.launch
  rw [balance,hk,ha,hb,initial_radius g.run,candidate,main]
  field_simp
  ring

lemma main_rate {F : ℝ → ℝ} (hp : 0 < p) (hr : 0 < F t) (hd : HasDerivAt F u t) :
    HasDerivAt (fun s => main p (F s)) (-(9/10)*adjustRate p (F t) u/(F t)^3) t := by
  have h₁ := (hasDerivAt_const t ((1+3/(500*p^2))/2)).div
    (hd.pow 2) (pow_ne_zero _ hr.ne')
  have h₂ := (hasDerivAt_const t (1/p^2)).div (hd.pow 3) (pow_ne_zero _ hr.ne')
  convert! (h₁.sub h₂).const_mul (9/10/p) using 1
  simp only [adjustRate,workLoss,Pi.pow_apply]
  field_simp
  ring

lemma third_rate {F Y : ℝ → ℝ} (hr : 0 < F t) (hd : HasDerivAt F u t)
    (hy : HasDerivAt Y a t) :
    HasDerivAt (fun s => Y s / F s^3) ((a - 3*u*Y t/F t)/F t^3) t := by
  convert! hy.div (hd.pow 3) (pow_ne_zero _ hr.ne') using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma fourth_rate {F Z : ℝ → ℝ} (hr : 0 < F t) (hd : HasDerivAt F u t)
    (hz : HasDerivAt Z b t) (p : ℝ) :
    HasDerivAt (fun s => 3*p*Z s/F s^4) ((3*p*b/F t-12*p*u*Z t/F t^2)/F t^3) t := by
  convert! (hz.const_mul (3*p)).div (hd.pow 4) (pow_ne_zero _ hr.ne') using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

end Kick

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
