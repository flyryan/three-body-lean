module

public import ThreeBody.SpatialTuneCoefficient

/-! # An exact list of contacts and a lower bound valid at every future time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

lemma duration (ht : 0 ≤ t) : t ∈ H.D ∧
    498 ≤ separation (H.f t) ∧ lengthAt H.f t ≤ 11/10 ∧
    500+49/50*p*t ≤ ‖jacobi mass H.f t‖ := by
  refine ⟨H.trial.tail.future ht,H.trial.separated ht,H.trial.short ht,?_⟩
  have h := real_inner_le_norm axis (jacobi mass H.f t)
  rw [Tilt.axis_norm,one_mul] at h
  exact (H.trial.height ht).trans h

lemma release : lengthAt H.f 0 = 1 := by
  change ‖pair (H.f 0)‖ = 1
  rw [H.trial.run.position,Tilt.initial_pair,Tilt.base_norm]

lemma regular (ht : 0 ≤ t) : Sundman.ordinary (H.f t) ↔ 0 < lengthAt H.f t :=
  ⟨fun h => norm_pos_iff.mpr ((ordinary_edges _).mp h).2.1,
    Ejection.outside_regular (H.trial.tail.apart ht)⟩

theorem collisions (ht : 0 ≤ t) :
    ¬ Sundman.ordinary (H.f t) ↔ ∃ n, t = H.date n ∧ H.reading n = 0 := by
  rw [H.regular ht,not_lt,show lengthAt H.f t ≤ 0 ↔ lengthAt H.f t = 0 from
    ⟨fun h => le_antisymm h (norm_nonneg _), fun h => h.le⟩]
  rcases ht.eq_or_lt with rfl|h
  · rw [H.release]
    exact iff_of_false one_ne_zero (by rintro ⟨n,hn,_⟩;exact (H.date_pos n).ne hn)
  exact H.when h

lemma minimize (h : a ≤ 1) (hi : ∀ n, a ≤ lengthAt H.f (H.date n)) (ht : 0 ≤ t) :
    a ≤ lengthAt H.f t := by
  obtain ⟨n,hn⟩ := (H.increasing_time.eventually (eventually_ge_atTop t)).exists
  obtain ⟨u,hu,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ht.trans hn))
    (show ContinuousOn (lengthAt H.f) (Icc 0 (H.date n)) from fun _ h =>
      (H.trial.leg.length_cont h.1).continuousWithinAt)
  apply le_trans _ (hl (show t ∈ Icc 0 (H.date n) from ⟨ht,hn⟩))
  rcases hu.1.eq_or_lt with h₀|h₀
  · rwa [←h₀,H.release]
  rcases hu.2.eq_or_lt with h₁|h₁
  · rw [h₁];exact hi n
  have hm : IsLocalMin (lengthAt H.f) u :=
    (eventually_mem_set.mpr (Icc_mem_nhds h₀ h₁)).mono fun _ h => hl h
  obtain ⟨m,rfl⟩ := (H.all_dates h₀).mp hm
  exact hi m

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
