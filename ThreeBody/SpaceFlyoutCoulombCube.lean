module

public import ThreeBody.SpaceFlyoutCoulombDepth

/-! # Exact time mean and a primitive for the cubed radial profile -/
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
open RadialPhase (mean mean_rate anomaly anomaly_mean mean_anomaly profile profile_cont)
variable {ν : ℝ}

def cube (x : ℝ) := profile x ^ 3 - 35/8

def swing (u : ℝ) :=
  sin u * (-55/24+27/8*cos u-4/3*cos u^2+1/4*cos u^3)

lemma cube_cont : Continuous cube :=
  (profile_cont.pow 3).sub continuous_const

lemma swing_rate (u : ℝ) :
    HasDerivAt swing (cube (mean u) * (1-cos u)) u := by
  have hs := hasDerivAt_sin u
  have hc := hasDerivAt_cos u
  have h := hs.mul ((((hc.const_mul (27/8)).const_add (-55/24)).sub
    ((hc.pow 2).const_mul (4/3))).add ((hc.pow 3).const_mul (1/4)))
  convert! h using 1
  rw [cube,profile,anomaly_mean]
  norm_num
  linear_combination (27/8 - 8/3*cos u + 3/4*cos u^2) * Real.sin_sq_add_cos_sq u

lemma cube_integral (x : ℝ) : Average.primitive cube x = swing (anomaly x) := by
  let F := fun u => Average.primitive cube (mean u)-swing u
  have hh : ∀ u, HasDerivAt F 0 u := by
    intro u
    have h := (Average.slope cube_cont (mean u)).comp u (mean_rate u)
    simpa only [sub_self] using! h.sub (swing_rate u)
  have hz : F 0 = 0 := by simp [F,Average.primitive,swing,mean]
  have he := sub_eq_zero.mp ((Average.zero_rate hh (anomaly x) 0).trans hz)
  simpa only [mean_anomaly] using he

lemma cube_period : Function.Periodic (Average.primitive cube) (2*π) := by
  intro x
  have h := RadialPhase.anomaly_shift x 1
  rw [Int.cast_one,one_mul] at h
  simp only [cube_integral,swing,h,cos_add_two_pi,sin_add_two_pi]

lemma cube_bound : ∃ b, ∀ t, |Average.primitive cube t| ≤ b := by
  have hc : Continuous (Average.primitive cube) :=
    continuous_iff_continuousAt.mpr fun t => (Average.slope cube_cont t).continuousAt
  obtain ⟨b,_,hb⟩ := (cube_period.compact_of_continuous (by positivity) hc).exists_isMaxOn
    (range_nonempty _) continuous_abs.continuousOn
  exact ⟨|b|,fun t => hb (mem_range_self t)⟩

end Tidal.LongRange

end ThreeBody.Space
