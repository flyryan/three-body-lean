module

public import ThreeBody.SpaceFlyoutCoulombCube

/-! # The oscillating first correction has zero mean -/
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

/-- A second bounded primitive. Integrating the first fluctuation does not
introduce a secular term, even at a zero of the radial model. -/
def sway (u : ℝ) :=
  7/6*cos u-4/3*cos u^2+11/18*cos u^3-1/12*cos u^4-13/36

lemma wave_cont : Continuous (Average.primitive Average.centered) :=
  continuous_iff_continuousAt.mpr fun t =>
    (Average.slope Average.centered_cont t).continuousAt

lemma sway_rate (u : ℝ) :
    HasDerivAt sway (Average.primitive Average.centered (mean u)*(1-cos u)) u := by
  have hc := hasDerivAt_cos u
  have h := ((((hc.const_mul (7/6)).sub ((hc.pow 2).const_mul (4/3))).add
    ((hc.pow 3).const_mul (11/18))).sub ((hc.pow 4).const_mul (1/12))).sub_const (13/36)
  convert! h using 1
  rw [Average.cumulative_square,Average.wave]
  norm_num
  linear_combination (sin u * (1-cos u)/3) * Real.sin_sq_add_cos_sq u

lemma wave_integral (x : ℝ) :
    Average.primitive (Average.primitive Average.centered) x = sway (anomaly x) := by
  let F := fun u => Average.primitive (Average.primitive Average.centered) (mean u)-sway u
  have hh : ∀ u, HasDerivAt F 0 u := by
    intro u
    have h := (Average.slope wave_cont (mean u)).comp u (mean_rate u)
    simpa only [sub_self] using! h.sub (sway_rate u)
  have hz : F 0 = 0 := by norm_num [F,Average.primitive,sway,mean]
  have he := sub_eq_zero.mp ((Average.zero_rate hh (anomaly x) 0).trans hz)
  simpa only [mean_anomaly] using he

lemma wave_period : Function.Periodic
    (Average.primitive (Average.primitive Average.centered)) (2*π) := by
  intro x
  have h := RadialPhase.anomaly_shift x 1
  rw [Int.cast_one,one_mul] at h
  simp only [wave_integral,sway,h,cos_add_two_pi]

lemma wave_bound :
    ∃ b, ∀ t, |Average.primitive (Average.primitive Average.centered) t| ≤ b := by
  have hc : Continuous (Average.primitive (Average.primitive Average.centered)) :=
    continuous_iff_continuousAt.mpr fun t => (Average.slope wave_cont t).continuousAt
  obtain ⟨b,_,hb⟩ := (wave_period.compact_of_continuous (by positivity) hc).exists_isMaxOn
    (range_nonempty _) continuous_abs.continuousOn
  exact ⟨|b|,fun t => hb (mem_range_self t)⟩

end Tidal.LongRange

end ThreeBody.Space
