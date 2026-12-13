module

public import ThreeBody.SpatialFamilyScale

/-! # Dividing a velocity uncertainty between a multiplier and independent changes -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

variable {l : ℝ}

theorem Box9.add (h : Box9 r X Y) (k : Box9 a Y V) : Box9 (r+a) X V := by
  intro i
  exact ⟨(abs_sub_le _ (Y.1 i) _).trans (add_le_add (h i).1 (k i).1),
    (abs_sub_le _ (Y.2.1 i) _).trans (add_le_add (h i).2.1 (k i).2.1),
    (abs_sub_le _ (Y.2.2 i) _).trans (add_le_add (h i).2.2 (k i).2.2)⟩

theorem Box9.mono (h : Box9 a X Y) (k : a ≤ r) : Box9 r X Y :=
  fun i => ⟨(h i).1.trans k,(h i).2.1.trans k,(h i).2.2.trans k⟩

/-- Divide the velocity tolerance between a common multiplier and
an independent error in each of the nine velocity coordinates. -/
structure Around (r l : ℝ) (M : Masses) (Q V : Triple3) : Prop where
  position : Box9 r Q Seven.initial
  constants : Parameters r M
  velocity : Box9 (r-|l-1|/500) V (Seven.velocities l)

theorem Around.base (h : Around r l M Q V) : Cube r M Q V := by
  have hv := (rescale_iff l (|l-1|/500)).mpr (by linarith)
  exact ⟨⟨h.position,(h.velocity.add hv.data.velocity).mono (by linarith)⟩,h.constants⟩

theorem Around.range (h : Around r l M Q V) : |l-1| ≤ 500*r := by
  have hv := (h.velocity 0).1
  have hc := (abs_nonneg _).trans hv
  linarith only [hc]

theorem Around.exact (hl : |l-1| ≤ 500*r) :
    Around r l Seven.masses Seven.initial (Seven.velocities l) := by
  have hr : 0 ≤ r := by linarith [abs_nonneg (l-1)]
  exact ⟨Box9.refl hr _,Parameters.fixed hr,Box9.refl (by linarith) _⟩

end Newton.Family

end ThreeBody.Space
