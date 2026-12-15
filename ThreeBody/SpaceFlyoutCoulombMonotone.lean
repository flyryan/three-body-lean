module

public import ThreeBody.SpaceFlyoutCoulombGrowth

/-! # A monotone measure of radial expansion -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Forward
variable (j : Forward M e D f)

/-- With S = √I and D = I′/2 this is S·(S′²−2e). -/
def score (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  (dilationAt M f t ^ 2 - 2*e*inertiaAt M f t)/radiusAt M f t

def potential (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  2*M.binding (f t)*radiusAt M f t

def pace (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  dilationAt M f t / inertiaAt M f t

include j

lemma identity (ht : 0 ≤ t) :
    score M e f t * radiusAt M f t =
      dilationAt M f t ^ 2 - 2*e*inertiaAt M f t :=
  div_mul_cancel₀ _ (j.rad_pos ht).ne'

lemma ceiling (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    score M e f t ≤ potential M f t := by
  have hh := Horizon.sundman M (f t) (deriv f t) 0 0 (j.pos ht)
  rw [←j.read ht ho,j.kinetic ht ho] at hh
  have hn : 0 ≤ Horizon.reserve (M.angular (f t) (deriv f t) 0 0) 0 0 := by
    unfold Horizon.reserve
    positivity
  rw [score,div_le_iff₀ (j.rad_pos ht),potential,mul_assoc (_*_) (radiusAt M f t),
    ←sq,j.rad_sq ht]
  unfold inertiaAt
  linarith only [hh,hn]

lemma score_cont (ht : 0 ≤ t) : ContinuousAt (score M e f) t :=
  (((j.dil_cont ht).pow 2).sub ((j.size_rate ht).continuousAt.const_mul (2*e))).div
    (j.radius_rate ht).continuousAt (j.rad_pos ht).ne'

lemma score_rate (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (score M e f) ((potential M f t - score M e f t) * pace M f t) t := by
  have h₁ := j.rad_pos ht
  have h₂ := j.pos ht
  have hs := ((j.dil_rate ht ho).pow 2).sub ((j.size_rate ht).const_mul (2*e))
  convert! hs.div (j.radius_rate ht) h₁.ne' using 1
  simp only [score,potential,pace,Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [←j.rad_sq ht]
  field_simp
  ring

lemma pace_pos (ht : 0 ≤ t) (hd : 0 < dilationAt M f t) :
    0 < pace M f t := div_pos hd (j.pos ht)

lemma increasing (hs : 0 ≤ s) (hd : 0 < dilationAt M f s) (ht : s ≤ t) :
    score M e f s ≤ score M e f t := by
  apply j.compare hs ht fun _ hu => j.score_cont (hs.trans hu.1)
  intro u hu ho
  have hp := hs.trans hu.1.le
  exact ⟨_,mul_nonneg (sub_nonneg.mpr (j.ceiling hp ho))
    (j.pace_pos hp (hd.trans_le (j.momentum hs hu.1.le))).le,j.score_rate hp ho⟩

lemma log_rate (ht : 0 ≤ t) :
    HasDerivAt (fun u => log (radiusAt M f u)) (pace M f t) t := by
  have hi := (j.radius_rate ht).log (j.rad_pos ht).ne'
  rw [div_div,←sq,j.rad_sq ht] at hi
  exact hi

end Forward

end Tidal.LongRange

end ThreeBody.Space
