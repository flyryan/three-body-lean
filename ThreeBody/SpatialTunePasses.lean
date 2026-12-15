module

public import ThreeBody.SpatialTuneLow
public import ThreeBody.SpatialAverageMinima

/-! # All positive-time local minima in ordinary time -/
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

theorem physical_low (n : ℕ) : RadialPhase.Low (lengthAt H.f) (H.date n) := by
  let s := H.tick n
  have hs : 0 < s := H.tick_pos n
  have he : ∀ᶠ u in 𝓝 s, u ≠ s → H.radius s < H.radius u :=
    eventually_nhdsWithin_iff.mp (H.strict n)
  obtain ⟨a,b,⟨ha,hb⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  let c := max a (s/2)
  have hc : c < s := max_lt ha (half_lt_self hs)
  have hv : 0 ≤ c := le_max_of_le_right (by positivity)
  have hd : ContinuousOn H.α (Icc c b) :=
    fun u hu => (H.ray.rate _ (hv.trans hu.1)).continuousAt.continuousWithinAt
  have hlo := H.ray.increasing hv hs.le hc
  have hhi := H.ray.increasing hs.le (hs.trans hb).le hb
  change ∀ᶠ t in 𝓝[≠] (H.α s), lengthAt H.f (H.α s) < lengthAt H.f t
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hlo hhi),
    self_mem_nhdsWithin] with t ht hne
  obtain ⟨u,hu,rfl⟩ := intermediate_value_Ioo (hc.trans hb).le hd ht
  apply hi (show u ∈ Ioo a b from ⟨(le_max_left _ _).trans_lt hu.1,hu.2⟩)
  rintro rfl
  exact hne rfl

theorem all_dates (ht : 0 < t) :
    IsLocalMin (lengthAt H.f) t ↔ ∃ n, t = H.date n := by
  constructor
  · intro hm
    obtain ⟨s,hs,he⟩ := H.through ht.le
    have hp := H.release_lt ht hs he
    rw [←he] at hm
    have hu : IsLocalMin H.radius s :=
      (H.ray.rate _ hs).continuousAt.eventually hm
    obtain ⟨n,hn⟩ := H.locate hp hu
    exact ⟨n,he.symm.trans (congrArg H.α hn)⟩
  rintro ⟨n,rfl⟩
  exact (H.physical_low n).minimum

theorem occurrence (ht : 0 < t) (h : lengthAt H.f t = 0) :
    ∃ n, t = H.date n := by
  apply (H.all_dates ht).mp
  exact Eventually.of_forall fun u => h.le.trans (show 0 ≤ lengthAt H.f u from norm_nonneg _)

theorem unbounded : (Average.minima H.f).NeBot := by
  apply frequently_iff_neBot.mp
  apply frequently_atTop.mpr
  intro a
  obtain ⟨n,hn⟩ := (H.increasing_time.eventually (eventually_ge_atTop a)).exists
  exact ⟨H.date n, hn,(H.physical_low n).minimum⟩

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
