module

public import ThreeBody.SpatialWeightFocus

/-! # Observation deadlines that leave a positive fraction of late first visits -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {A : ℝ → Set ℝ} {P L : ℝ}

/-- Launches selected by a deadline rule. The missed successes have
their first visit later than any fixed pass as R decreases. -/
structure Observation (φ : ℝ → ℝ) (A : ℝ → Set ℝ) (b : ℝ) : Prop where
  event : Event φ A
  postponed : Waits φ (fun R => close φ R \ A R)
  seen : Tendsto (fun R => conditional volume φ (A R) R) (𝓝[>] 0) (𝓝 b)
  unfinished : b < 1

lemma less_one (hz : 0 < z) : distribution z < 1 := by
  unfold distribution
  split
  · linarith
  exact sub_lt_self _ (by positivity)

lemma grow (ha : 0 < a) (hz : 0 < z) :
    Tendsto (fun R : ℝ => z*(a/R)^((1:ℝ)/6)) (𝓝[>] 0) atTop := by
  have hh := (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).comp
    (root_tends ha (show (0:ℝ)<1/6 by norm_num))
  refine (hh.const_mul_atTop hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hr' : 0 < R := hr
  simp only [Function.comp_apply]
  rw [←Real.inv_rpow (by positivity),inv_div]

def byTime (φ : ℝ → ℝ) (P L z R : ℝ) := before φ (z*timeScale P L R) R
def byCount (φ : ℝ → ℝ) (P L z R : ℝ) := within φ ⌊z*countScale P L R⌋₊ R

lemma at_time (hr : Record H P L) (hz : 0 < z) :
    Observation φ (byTime φ P L z) (distribution z) := by
  have h := grow (mul_pos (pow_pos hr.period 2) hr.depth) hz
  exact ⟨Eventually.of_forall fun _ => ⟨measurable_before H _ _, Wait.restricted ..⟩,
    wait_clock H h, hr.clock z hz, less_one hz⟩

lemma at_count (hr : Record H P L) (hz : 0 < z) :
    Observation φ (byCount φ P L z) (distribution z) := by
  have h := grow (div_pos hr.depth (pow_pos hr.period 4)) hz
  have hn : Tendsto (fun R : ℝ => z*countScale P L R) (𝓝[>] 0) atTop := by
    refine h.congr fun R => ?_
    unfold countScale
    rw [div_div]
  exact ⟨Eventually.of_forall fun _ => ⟨measurable_within H _ _, within_close H _ _⟩,
    wait_counts (tendsto_nat_floor_atTop.comp hn), hr.counts z hz, less_one hz⟩

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
