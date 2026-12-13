module

public import ThreeBody.SpatialResponseCase
public import ThreeBody.SpatialResponseAround

/-! # Fourteen moving predictions on a continuous interval of launch multipliers -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

variable {l : ℝ} {b : Box} {gs : List Panel}

/-- Accuracy of the evaluated formulas for the motion under the
actual initial data, including the exact identification of the events. -/
structure Predicted (l : ℝ) (b : Box) (M : Masses) (Q V : Triple3)
    (F : ℝ → Triple3) : Prop extends Outcome exact12 b M Q V F where
  comparison : ∃ σ, Nominal.Agreement F σ ∧ Quarter l F σ ∧
    Seven.Within (l/2) σ (Nominal.readings F σ)
  fifth : ∃ a u d : Fin 7 → ℝ,
    Surface.Profile F 0 12 Nominal.list Extended.clock12 a u d ∧
    Extended.ClosestOn F 0 12 .bc (u 4)

theorem fifthNarrow : Extended.Wins Nominal.list ⟨4,by decide⟩ := by decide +kernel

theorem Outcome.predicted (h : Outcome exact12 b M Q V F)
    (hl : |l-1| ≤ 1/2^84) : Predicted l b M Q V F := by
  have hv := h.timeline
  change ∃ a u d : Fin 7 → ℝ,
    Surface.Profile F 0 ((12:ℚ):ℝ) Nominal.list Extended.clock12 a u d at hv
  push_cast at hv
  obtain ⟨a,u,d,hp⟩ := hv
  have hs := boundary (by norm_num) hp
  exact ⟨h,⟨u,predictions hp.toEnumeration hl⟩,
    a,u,d,hp,Extended.closestOn hp.toEpisodes hs.1 hs.2 fifthNarrow⟩

theorem calibrated (hc : checkBox exact12 gs = some b)
    (h : Around (1/2^256) l M Q V) : ∃! F, Predicted l b M Q V F := by
  have hj : Cube (exact12.radius:ℝ) M Q V := by
    change Cube (((1:ℚ)/2^256:ℚ):ℝ) M Q V
    push_cast
    exact h.base
  obtain ⟨f,hf,hu⟩ := uniform hc hj
  have hl : |l-1| ≤ 1/2^84 := h.range.trans (by norm_num)
  exact ⟨f,hf.predicted hl,fun g hg => hu g hg.toOutcome⟩

/-- One accepted list proves the polynomial predictions at every
multiplier in a nondegenerate closed interval centered at one. -/
theorem interval (hc : checkBox exact12 gs = some b) :
    ∀ l : ℝ, |l-1| ≤ 500*(1/2^256) →
      ∃! F, Predicted l b Seven.masses Seven.initial (Seven.velocities l) F :=
  fun _ hl => calibrated hc (Around.exact hl)

end Newton.Family

end ThreeBody.Space
