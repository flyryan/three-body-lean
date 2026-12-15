module

public import ThreeBody.SpatialAverageGeometry
public import ThreeBody.SpaceFlyoutSlopeApproach

/-! # Collision-free near misses with prescribed energy and genuine spatial motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open Shooting.Inclined (Approach spatial_approach)
variable {D : Set ℝ} {Q V : Triple3} {f : ℝ → Triple3} {h : ℝ}

/-- A prescribed lower bound on the launch separation may be negative.
Beyond a sufficiently late time the departure is at least linear. -/
theorem outcome (g : Approach M e h Q V D f) : Outcome D f := by
  obtain ⟨v,hv,hg⟩ := g.recedes
  refine ⟨⟨max 0 (-2*h/v),v/2,div_pos hv two_pos,?_,?_⟩,
    0,2*‖pair Q‖,lt_of_le_of_lt (norm_nonneg _) (g.bounded 0 le_rfl).2,
    fun t ht => (g.bounded t ht).2.le⟩
  · exact (Ici_subset_Ici.mpr (le_max_left _ _)).trans g.future
  intro t ht
  have hs := (div_le_iff₀ hv).mp ((le_max_right _ _).trans ht)
  linarith only [hg t ((le_max_left _ _).trans ht),hs]

/-- The hypotheses are all expressed in physical time. -/
structure Exact (M : Masses) (e h : ℝ) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3)
    : Prop extends Approach M e h Q V D f where
  limit : ∃ (l θ : ℝ) (W d : E), 0 < l ∧ 0 < ‖W‖ ∧ ‖d‖ = 1 ∧ Oblique W d ∧
    Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
    RadialPhase.Close (fun t => pair (f t)) (fun t => RadialPhase.radial (gm M) l θ t • d) ∧
    0 < depth M (gm M/l^2) W d ∧ Sharp M f (gm M/l^2) W d

theorem exact_of_approach (g : Approach M e h Q V D f) : Exact M e h Q V D f := by
  obtain ⟨l,θ,W,d,hl,hw,hd,ha,hb,hW,hx⟩ := g.asymptote
  have hz : Oblique W d := by
    refine ⟨ha.ne',fun he => ?_⟩
    rw [he] at hb
    exact lt_irrefl _ hb
  have hs := sharp (Ejection.journey g.motion) (outcome g) g.zero hw hW hl hx
  exact ⟨g,l,θ,W,d,hl,hw,hd,hz,hW,hx,
    (depth_pos M (div_pos (gm_pos M) (sq_pos_of_pos hl)) hw).mpr hz,hs⟩

/-- All positive masses and G. Both the centered energy e and the
requested exterior clearance h are arbitrary. The positive determinant
rules out confinement to a fixed plane in relative coordinates. -/
theorem spatial (M : Masses) (e h : ℝ) :
    ∃ Q V D f, Exact M e h Q V D f ∧
      0 < ⟪moment (pair Q) (Flyout.offset M Q),Flyout.offset M V⟫ := by
  obtain ⟨Q,V,D,f,g,hv⟩ := spatial_approach M e h
  exact ⟨Q,V,D,f,exact_of_approach g,hv⟩

end Tidal.Average

end ThreeBody.Space
