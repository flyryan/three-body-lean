module

public import ThreeBody.SpaceFlyoutMomentsExternal

/-! # Direction of the outer Jacobi vector throughout a trial -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
variable (g : Trial p k D f)
include g

lemma extent (ht : 0 ≤ t) : 500 ≤ rho mass f t := by
  have h := g.clear ht
  unfold clearance at h
  linarith only [h]

lemma far (ht : 0 ≤ t) : 0 < ‖jacobi mass f t‖ := by
  change 0 < rho mass f t
  linarith only [extent g ht]

lemma outer_deriv (ht : 0 ≤ t) : HasDerivAt (rho mass f) (radialSpeed mass f t) t :=
  BoundedPair.outer_rate (g.physical ht) (g.tail.apart ht) (far g ht)

lemma outskirts (ht : 0 ≤ t) :
    HasDerivAt (jacobi mass f) (deriv (jacobi mass f) t) t :=
  (Ejection.spectator_diff (g.physical ht) (g.tail.apart ht)).hasDerivAt

lemma close_axis (ht : 0 ≤ t) :
    ‖face (jacobi mass f t) - axis‖ ≤ 1/10000000 := by
  have hi : face (jacobi mass f 0) = axis := by
    rw [face,show jacobi mass f 0 = Flyout.offset mass (f 0) from rfl,g.run.position,
      offset_norm,initial_offset,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  let b := fun s => (1/100000) / rho mass f s
  let n := fun s => face (jacobi mass f s)
  have he : ‖n t - n 0‖ ≤ b 0 - b t := by
    apply displacement ht
    intro s hs
    have hp : 0 < rho mass f s := far g hs.1
    have hc := outer_deriv g hs.1
    refine ⟨_,_,(hc.inv hp.ne').smul (outskirts g hs.1),
      (hasDerivAt_const s (1/100000:ℝ)).div hc hp.ne',?_⟩
    change ‖‖jacobi mass f s‖⁻¹ • deriv (jacobi mass f) s +
      (-Early.outward (jacobi mass f s) (deriv (jacobi mass f) s)/‖jacobi mass f s‖^2) •
        jacobi mass f s‖ ≤ _
    rw [face_rate (far g hs.1),zero_mul,zero_sub,neg_div,neg_neg]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [show ‖moment (jacobi mass f s) (deriv (jacobi mass f) s)‖ ≤ 1/200000 from small_outside g hs.1,Shift.Cost.lower g hs.1,g.fast]
  have hc : 0 < rho mass f t := far g ht
  unfold n b at he
  rw [hi,initial_radius g.run] at he
  exact he.trans ((sub_le_self _ (by positivity)).trans (by norm_num))

lemma slow_cross (ht : 0 ≤ t) :
    |‖deriv (jacobi mass f) t‖^2 - radialSpeed mass f t ^2| ≤ 1/1000000000000 := by
  have hr := extent g ht
  change 500 ≤ ‖jacobi mass f t‖ at hr
  rw [radialSpeed,area_eq (far g ht),abs_of_nonneg (sq_nonneg _)]
  have h : ‖moment (jacobi mass f t) (deriv (jacobi mass f) t)‖ / ‖jacobi mass f t‖ ≤
      1/1000000 := by
    rw [div_le_iff₀ (far g ht)]
    linarith only [show ‖moment (jacobi mass f t) (deriv (jacobi mass f) t)‖ ≤ 1/200000 from small_outside g ht,hr]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)

end Tidal.Shooting.Moments

end ThreeBody.Space
