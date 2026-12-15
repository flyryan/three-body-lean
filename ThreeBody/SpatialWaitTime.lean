module

public import ThreeBody.SpatialWaitClock

/-! # The physical clock and the time between successive passes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {p q : ℝ} {F : Sweep p k} {G : Sweep q l}

lemma change_time (F : Sweep p k) (hs : 0 ≤ s) (ht : s ≤ t) :
    F.α t - F.α s ≤ 2*(t-s) := by
  have hu := Burrau.increase (p₀:=fun x => 2*x-F.α x) ht (by
    intro x hx
    have hp := hs.trans hx.1
    exact ⟨_,((hasDerivAt_id' x).const_mul _).sub (F.ray.rate x hp),
      by linarith only [F.trial.short (F.ray.nonneg hp)]⟩)
  linarith only [hu]

lemma time_lipschitz (F : Sweep p k) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |F.α s-F.α t| ≤ 2*|s-t| := by
  rw [abs_le]
  constructor
  · linarith only [show F.α t-F.α s ≤ 2*|s-t| by
      rcases le_total s t with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [change_time F hs h]
      exact (sub_nonpos.mpr (F.ray.increasing.monotoneOn ht hs h)).trans (by positivity)]
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact change_time F ht h
  exact (sub_nonpos.mpr (F.ray.increasing.monotoneOn hs ht h)).trans (by positivity)

lemma time_gap (F : Sweep p k) (n : ℕ) : F.date (n+1) - F.date n ≤ 10 := by
  have hm := change_time F (F.tick_nonneg n) (F.ticks (Nat.lt_succ_self n)).le
  unfold Sweep.date
  linarith only [hm,Spacing.duration F n]

lemma reach (F : Sweep p k) (ht : 0 ≤ t) : ∃ s ≥ 0, F.α s = t := by
  obtain ⟨u,hu,hu'⟩ := ((F.ray.future.eventually (eventually_ge_atTop t)).and
    (eventually_ge_atTop 0)).exists
  have hc : ContinuousOn F.α (Icc 0 u) :=
    fun x hx => (F.ray.rate x hx.1).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hu' hc
    (show t ∈ Icc (F.α 0) (F.α u) from ⟨F.ray.start.le.trans ht,hu⟩)
  exact ⟨s,hs.1,he⟩

lemma monotone_slope (h : q ≤ p) : slope q ≤ slope p := by
  unfold slope
  gcongr

lemma runway_speed (h : q ≤ p) (hs : 0 ≤ s) :
    runway (slope q) s ≤ runway (slope p) s := by
  unfold runway
  have hm := monotone_slope h
  gcongr

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
