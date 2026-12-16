module

public import ThreeBody.SpaceFlyoutCoulombOrbitRecord
public import ThreeBody.SpatialSignalLaunch

/-! # Masses from finitely many derivatives at a single ordinary instant -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Echo

open ThreeBody.Release
open Ejection (jacobi)
open RadialPhase (Repeats)
open Signal (SameRecord)

variable {M N : Masses} {Q V P Z : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {n : ℕ}
  {t e : ℝ}

/-- The competing system need not be known to last forever, to escape,
to have the same energy or to have a varying limiting pair distance. -/
def Weighs (n : ℕ) (t : ℝ) (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) :=
  ∀ {N : Masses} {P Z : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
    MaximalFlight N P Z F g → Sundman.ordinary P → t ∈ F → Sundman.ordinary (g t) →
    M.G = N.G → M.total = N.total →
    (∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t = iteratedDeriv i (inertiaAt N g) t) →
    SameRecord M N D F f g ∧ e = N.energyOf P Z ∧ ∃ L u W W' X Y,
      Choice N g L u ∧ SamePair M L ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      Tendsto (deriv (jacobi L u)) atTop (𝓝 W') ∧ ‖W‖ = ‖W'‖ ∧
      Repeats f X ∧ Repeats u Y ∧ ∀ s, ‖X s‖ = ‖Y s‖

/-- The same finite order applies uniformly to all the systems in the class.
Both motions must be ordinary at the time of the derivatives. -/
theorem finite_masses :
    ∃ n : ℕ, ∀ {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3} {e t : ℝ},
      MaximalFlight M Q V D f → Sundman.ordinary Q → Ici 0 ⊆ D →
      Reveals M e D f → t ∈ D → Sundman.ordinary (f t) → Weighs n t M e D f := by
  obtain ⟨n,h⟩ := Signal.finite_record
  refine ⟨n,?_⟩
  intro M Q V D f e t H ho hd hr ht ha N P Z F g K hp hu hb hg hm he
  have hh := (h H K ho hp ⟨ht,hu⟩ ha hb).mp he
  have hd' : Ici 0 ⊆ F := hh.lifetime ▸ hd
  have hl : inertiaAt M f =ᶠ[atTop] inertiaAt N g :=
    (eventually_ge_atTop (0:ℝ)).mono fun _ hy => hh.size (hd hy)
  exact ⟨hh,hr.same_record hg hm K hd' hl⟩

theorem measured_masses {r l h : ℝ} (A : Passage.Measured M r l h Q V f) (hr : 0 < r)
    (R : Reveals M e univ f) : ∃ n : ℕ, Weighs n 0 M e univ f := by
  obtain ⟨n,h⟩ := finite_masses
  have ha := (A.clearance 0).ordinary hr
  exact ⟨n,h A.maximal (A.maximal.position ▸ ha) (subset_univ _) R (mem_univ _) ha⟩

end ThreeBody.Space.Tidal.LongRange.Echo
