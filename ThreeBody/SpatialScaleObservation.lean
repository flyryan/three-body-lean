module

public import ThreeBody.SpatialScaleReliable

/-! # A finite rational catalogue with unknown and independent clock errors -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

variable {ι : Type*} [Finite ι]

theorem shared_interval (T : ι → Entry) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ i, Icc 0 r ⊆ (T i).domain := by
  have hu : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, u ∈ (T i).domain := eventually_all.mpr
    (fun i => (T i).maximal.flight.isOpen.mem_nhds (T i).maximal.flight.origin)
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp hu
  obtain ⟨s,hs,h₁,h₂⟩ := show ∃ s, 0 < s ∧ s < r ∧ s < b from by
    simpa only [lt_min_iff] using exists_between (lt_min hr hb)
  refine ⟨s,hs,h₂,fun i u h => hd ?_ i⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]
  exact h.2.trans_lt h₁

/-- For any finite list of valid rational starts and any positive
deadline there is a common rational reading time before the deadline.
If one entry escapes with repeated collisions, a reading fitting that
entry can match only entries equivalent under the exact test. -/
theorem early (X : ι → legal) (hb : 0 < b) :
    ∃ q δ ε : ℚ, 0 < q ∧ (q:ℝ) < b ∧ 0 < δ ∧ 0 < ε ∧
      (∀ u : ℝ, |u-q| < δ → 0 < u ∧ u < b ∧ ∀ i, u ∈ (entry (X i)).domain) ∧
      ∀ i j u v z, Outcome (entry (X i)).domain (entry (X i)).path →
        Contacts (entry (X i)).path → |u-(q:ℝ)| < δ → |v-(q:ℝ)| < δ →
        |(entry (X i)).readAt u-z| ≤ ε → |(entry (X j)).readAt v-z| ≤ ε →
        run (X i).1 (X j).1=.equivalent := by
  obtain ⟨r,hr,hrb,hd⟩ := shared_interval (fun i => entry (X i)) hb
  obtain ⟨q,δ,ε,hq,hqr,hδ,hε,hl,hm⟩ := reliable_reading (fun i => entry (X i)) hr hd
  refine ⟨q,δ,ε,by exact_mod_cast hq,hqr.trans hrb,hδ,hε,?_,?_⟩
  · intro u hu
    obtain ⟨hp,ht⟩ := hl u hu
    exact ⟨hp,ht.trans hrb,fun i => hd i ⟨hp.le,ht.le⟩⟩
  intro i j u v z ho hc hu hv h₁ h₂
  exact (recurrent (X i).2 (X j).2 (entry (X i)).maximal
    (entry (X j)).maximal ho hc).mpr (hm i j u v z hu hv h₁ h₂)

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
