module

public import ThreeBody.SpaceFlyoutCoulombFifth

/-! # Second primitive of the centered third radial moment -/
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

def rock (u : ℝ) :=
  55/24*cos u-17/6*cos u^2+113/72*cos u^3-19/48*cos u^4+1/20*cos u^5-491/720

lemma osc3_cont : Continuous (Average.primitive cube) :=
  continuous_iff_continuousAt.mpr fun t =>
    (Average.slope cube_cont t).continuousAt

lemma rock_rate (u : ℝ) :
    HasDerivAt rock (Average.primitive cube (mean u)*(1-cos u)) u := by
  have hc := hasDerivAt_cos u
  have h := (((((hc.const_mul (55/24)).sub ((hc.pow 2).const_mul (17/6))).add
    ((hc.pow 3).const_mul (113/72))).sub ((hc.pow 4).const_mul (19/48))).add
    ((hc.pow 5).const_mul (1/20))).sub_const (491/720)
  convert! h using 1
  rw [cube_integral,anomaly_mean,swing]
  norm_num
  ring

lemma osc3_integral (x : ℝ) :
    Average.primitive (Average.primitive cube) x = rock (anomaly x) := by
  let F := fun u => Average.primitive (Average.primitive cube) (mean u)-rock u
  have hh : ∀ u, HasDerivAt F 0 u := by
    intro u
    have h := (Average.slope osc3_cont (mean u)).comp u (mean_rate u)
    simpa only [sub_self] using! h.sub (rock_rate u)
  have hz : F 0 = 0 := by norm_num [F,Average.primitive,rock,mean]
  have he := sub_eq_zero.mp ((Average.zero_rate hh (anomaly x) 0).trans hz)
  simpa only [mean_anomaly] using he

lemma osc3_period : Function.Periodic
    (Average.primitive (Average.primitive cube)) (2*π) := by
  intro x
  have h := RadialPhase.anomaly_shift x 1
  rw [Int.cast_one,one_mul] at h
  simp only [osc3_integral,rock,h,cos_add_two_pi]

lemma osc3_bound :
    ∃ b, ∀ t, |Average.primitive (Average.primitive cube) t| ≤ b := by
  have hc : Continuous (Average.primitive (Average.primitive cube)) :=
    continuous_iff_continuousAt.mpr fun t => (Average.slope osc3_cont t).continuousAt
  obtain ⟨b,_,hb⟩ := (osc3_period.compact_of_continuous (by positivity) hc).exists_isMaxOn
    (range_nonempty _) continuous_abs.continuousOn
  exact ⟨|b|,fun t => hb (mem_range_self t)⟩

end Tidal.LongRange

end ThreeBody.Space
