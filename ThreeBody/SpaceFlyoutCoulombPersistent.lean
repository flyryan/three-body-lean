module

public import ThreeBody.SpaceFlyoutCoulombJoint

/-! # Every flight whose size tends to infinity has exactly one edge pattern and one scalar reading -/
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

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

lemma slow_edge (j : Forward M e D f) (he : e = 0)
    (hf : ¬ Tendsto (score M e f) atTop atTop) : Shows f .slow := by
  obtain ⟨b,hb,hh⟩ := j.edge_floor hf
  exact ⟨tendsto_atTop_mono' atTop hh (j.unbounded.const_mul_atTop hb),
    by simpa only [norm_zero] using ratio_length (j.loose_slow he hf)⟩

theorem all_apart (j : Forward M e D f)
    (hf : ¬ Tendsto (score M e f) atTop atTop) : Match M e D f := by
  rcases j.loose_labels hf with ⟨he,ha,hb,hc⟩|⟨he,ha,hb,hc⟩
  · obtain ⟨a,hk,hl⟩ := j.finite_level hf
    have hu := mul_pos (by norm_num : (0:ℝ)<9/4) ((kappa_pos M).trans_le hk)
    exact ⟨.parabolic,⟨.slow,.slow,.slow,slow_edge j he hf,
      slow_edge j.cycle he (by rwa [cycle_score]),
      slow_edge j.cycle.cycle he (by rwa [cycle_score,cycle_score]),rfl⟩,
      .slow (slow_mark j he hf),he,⟨ha,hb,hc⟩,j.finite_gap hf,_,hu,j.zero_growth he hl⟩
  exact ⟨.hyperbolic,⟨.fast,.fast,.fast,fast_edge ha,fast_edge hb,fast_edge hc,rfl⟩,
    .fast (fast_mark j he hf),he,ha,hb,hc⟩

theorem nonnegative_case (H : MaximalFlight M Q V D f)
    (j : Forward M e D f) : Match M e D f := by
  by_cases hf : Tendsto (score M e f) atTop atTop
  · rcases j.choose hf with ha|hb|hc
    · exact core_case H j hf ha
    · exact (core_case (cycle_maximal H) j.cycle (by rwa [cycle_score]) hb).unshift
    · exact (core_case (cycle_maximal (cycle_maximal H)) j.cycle.cycle
        (by rwa [cycle_score,cycle_score]) hc).unshift.unshift
  exact all_apart j hf

theorem expanding (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (hi : Tendsto (inertiaAt M f) atTop atTop) : Match M (M.energyOf Q V) D f := by
  rcases lt_or_ge (M.energyOf Q V) 0 with he|he
  · rcases Drifting.select_pair H.flight hd he hi with ha|hb|hc
    · exact remote_case H ha
    · exact (remote_case (cycle_maximal H) hb).unshift
    · exact (remote_case (cycle_maximal (cycle_maximal H)) hc).unshift.unshift
  exact nonnegative_case H ⟨Ejection.journey H,hd,he⟩

theorem persistent_iff (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (hi : Tendsto (inertiaAt M f) atTop atTop) (m : Mode) :
    UnboundedTrace M (inertiaAt M f) m ↔ Distances M f m := by
  obtain ⟨n,h⟩ := expanding H hd hi
  constructor
  · intro hh
    exact (hh.unique h.trace).symm ▸ h.edges
  intro hh
  exact (hh.unique h.edges).symm ▸ h.trace

end Inertia

end Tidal.LongRange

end ThreeBody.Space
