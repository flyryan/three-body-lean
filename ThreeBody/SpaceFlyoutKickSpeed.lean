module

public import ThreeBody.SpaceFlyoutKickMotion

/-! # An explicit two-term reciprocal-speed estimate -/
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

def workLoss (R : ℝ) := 3*(1/500 - 1/R)
def adjustRate (p R u : ℝ) := (1+workLoss R/p^2)*u/p

lemma loss_interval (hr : 500 ≤ R) : workLoss R ∈ Icc (0:ℝ) (3/500) := by
  have hp : 0 < R := by linarith
  unfold workLoss
  constructor <;> linarith only [one_div_le_one_div_of_le (by norm_num) hr,one_div_pos.mpr hp]

lemma speed_bound (hp : 1 ≤ p) (hu : 99/100*p ≤ u) (hr : 500 ≤ R)
    (ha : |u^2-p^2+6*(1/500-1/R)| ≤ 1/100000) : |u-p| ≤ 61/10000 := by
  have h := loss_interval hr
  unfold workLoss at h
  have hi : |(u-p)*(u+p)| ≤ 1201/100000 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,h.1,h.2]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ u+p by linarith)] at hi
  have hz := mul_le_mul_of_nonneg_left (show 199/100 ≤ u+p by linarith) (abs_nonneg (u-p))
  linarith only [hi,hz]

lemma work_error (hp : 1 ≤ p) (hu : 99/100*p ≤ u) (hr : 500 ≤ R)
    (ha : |u^2-p^2+6*(1/500-1/R)| ≤ 1/100000) :
    |adjustRate p R u - 1| ≤ 61/1000000 := by
  have hp' := zero_lt_one.trans_le hp
  have hd := speed_bound hp hu hr ha
  have hb := abs_le.mp hd
  have hc := loss_interval hr
  have hh : |2*workLoss R*(u-p)/p| ≤ (6/500)*(61/10000) := by
    rw [abs_div,abs_mul,abs_of_pos hp',abs_of_nonneg (by linarith only [hc.1] :
      0 ≤ 2*workLoss R),div_le_iff₀ hp']
    apply (mul_le_mul (by linarith only [hc.2] : 2*workLoss R ≤ 6/500) hd
      (abs_nonneg _) (by norm_num)).trans
    exact le_mul_of_one_le_right (by norm_num) hp
  have hid : (adjustRate p R u - 1)*(2*p^2) =
      (u^2-p^2+6*(1/500-1/R)) - (u-p)^2 + 2*workLoss R*(u-p)/p := by
    unfold adjustRate workLoss
    have hr' : 0 < R := by linarith
    field_simp
    ring
  have hb' : |(adjustRate p R u - 1)*(2*p^2)| ≤ 122/1000000 := by
    rw [hid,abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
      sq_le_sq' hb.1 hb.2,sq_nonneg (u-p),(abs_le.mp hh).1,(abs_le.mp hh).2]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*p^2)] at hb'
  linarith only [hb',mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hp 2)
    (abs_nonneg (adjustRate p R u - 1))]

end Kick

open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma out_close (ht : 0 ≤ t) : |radialSpeed mass f t - p| ≤ 61/10000 :=
  speed_bound g.fast (g.out_lower ht) (g.out_bound ht) (g.work ht)

lemma rate_close (ht : 0 ≤ t) :
    |adjustRate p (rho mass f t) (radialSpeed mass f t) - 1| ≤ 61/1000000 :=
  work_error g.fast (g.out_lower ht) (g.out_bound ht) (g.work ht)

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
