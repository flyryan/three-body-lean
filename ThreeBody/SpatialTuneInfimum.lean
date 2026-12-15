module

public import ThreeBody.SpatialTuneLimit

/-! # Every sequence of late minima attains the global lower limit -/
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

open Average (minima at_minima minima_top)

theorem persistent (h : Tendsto H.innerGap atTop (𝓝 a)) :
    Tendsto (lengthAt H.f) (minima H.f) (𝓝 a) :=
  (h.mono_left minima_top).congr' (by
    filter_upwards [at_minima,(eventually_gt_atTop (0:ℝ)).filter_mono minima_top] with t hm ht
    exact (H.upper ht hm).symm)

lemma limit_inf (h : Tendsto H.innerGap atTop (𝓝 a)) :
    liminf (lengthAt H.f) atTop = a := by
  have := H.unbounded
  have hm := H.persistent h
  have hb : IsBoundedUnder (· ≥ ·) atTop (lengthAt H.f) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun _ => norm_nonneg _)
  have hc := hm.isCoboundedUnder_ge
  have hq : IsCoboundedUnder (· ≥ ·) atTop (lengthAt H.f) := by
    obtain ⟨b,hb⟩ := hc
    exact ⟨b,fun d hd => hb d (hd.filter_mono (map_mono minima_top))⟩
  apply le_antisymm
  · exact (liminf_le_liminf_of_le minima_top hb hc).trans_eq hm.liminf_eq
  rw [←h.liminf_eq]
  exact liminf_le_liminf ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => H.lower ht)
    h.isBoundedUnder_ge hq

theorem minima_law :
    let d := liminf (lengthAt H.f) atTop
    (minima H.f).NeBot ∧ Tendsto (lengthAt H.f) (minima H.f) (𝓝 d) ∧
      ∃ h, Tendsto (instant mass H.trial.leg.e H.f) atTop (𝓝 h) ∧
        Peri h (target p k) d := by
  obtain ⟨h,he,hh,hu⟩ := H.limit_gap
  dsimp only
  rw [H.limit_inf hu]
  have ha : Tendsto (lengthAt H.f ∘ H.date) atTop (𝓝 (gap h (target p k))) :=
    (hu.comp H.increasing_time).congr fun n => (H.peri n).exact_gap.symm
  refine ⟨H.unbounded,H.persistent hu,h,he,hh,H.trial.small_target,
    isClosed_Icc.mem_of_tendsto ha (Eventually.of_forall fun n => (H.peri n).short),?_⟩
  exact tendsto_nhds_unique (H.limit.pow 2)
    (((ha.const_mul 4).add (((he.comp H.increasing_time).const_mul 2).mul (ha.pow 2))).congr
      fun n => (H.peri n).identity.symm)

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
