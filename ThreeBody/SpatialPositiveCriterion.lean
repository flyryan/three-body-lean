module

public import ThreeBody.SpatialPositiveGlobal
public import ThreeBody.SpatialTotal

/-! # All future times are reachable exactly when a single test time is reached -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

/-- Any finite endpoint of the continued spatial solution satisfies
both radial estimates. The assertion uses the supremum of the actual
time domain, with no assumption about a continuous velocity at contact. -/
theorem finite_window (H : Run M e z) (he : 0 ≤ e) (hc : Clear z 0)
    (hb : BddAbove (lifetime M e z)) :
    tip M e z ∈ Icc (initialTime e (inertia M (z 0)) (-radial (z 0)))
      (radialTime e (kappa M) (inertia M (z 0))) := by
  have h := H.total hb hc
  have h₀ : M.energyOf (orbit M e z 0) (speed M e z 0) = e := by
    rw [H.starts.1,H.starts.2,(H.valid 0).energyOf hc]
  have h₁ := he.trans_eq h₀.symm
  have hh := dates h h₁
  rw [from_data h h₁,latest,h₀,H.starts.1,H.starts.2,Masses.inward,
    (H.valid 0).radial_eq hc] at hh
  exact hh

theorem complete_of_test (H : Run M e z) (he : 0 ≤ e) (hc : Clear z 0)
    (ht : radialTime e (kappa M) (inertia M (z 0)) ≤ T)
    (h : T ∈ lifetime M e z) : ¬ BddAbove (lifetime M e z) := by
  rintro hb
  obtain ⟨t,rfl⟩ := h
  exact (H.below_tip hb t).not_ge ((finite_window H he hc hb).2.trans ht)

lemma all_future (H : Run M e z) (hb : ¬ BddAbove (lifetime M e z)) :
    Ici 0 ⊆ lifetime M e z := by
  intro t ht
  obtain ⟨s,hs,hst⟩ := not_bddAbove_iff.mp hb t
  exact H.live_interval.out (at_zero M e z) hs ⟨ht,hst.le⟩

lemma criterion (H : Run M e z) (he : 0 ≤ e) (hc : Clear z 0)
    (ht : radialTime e (kappa M) (inertia M (z 0)) ≤ T) :
    T ∈ lifetime M e z ↔ Ici 0 ⊆ lifetime M e z := by
  refine ⟨fun h => all_future H (complete_of_test H he hc ht h),fun h => h ?_⟩
  have h₀ := (bracket he (kappa_pos M) (inertia_pos H 0) 0).1
  exact (show (0:ℝ) ≤ radialTime e (kappa M) (inertia M (z 0)) from h₀).trans ht

end PositiveTime

end Horizon

end ThreeBody.Space
