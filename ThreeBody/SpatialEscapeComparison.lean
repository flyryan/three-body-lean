module

public import ThreeBody.SpatialEscapeChoice
public import ThreeBody.SpaceFlyoutBounded

/-! # Comparison with the simpler shifted-distance test -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

lemma heavy_lt (M : Masses) : heavy M < 1 := by
  linarith only [weights M,light_pos M]

lemma work_below (hL : 0 < L) (hn : L < R) (M : Masses) :
    potential M R L < 1/(R-L) := by
  have hp := mul_lt_of_lt_one_left hL (heavy_lt M)
  have hv := mul_pos (light_pos M) hL
  have h₁ := div_lt_div_of_pos_left (light_pos M) (sub_pos.mpr hn)
    (show R-L < R-heavy M*L by linarith only [hp])
  have h₂ := div_lt_div_of_pos_left (heavy_pos M) (sub_pos.mpr hn)
    (show R-L < R+light M*L by linarith only [hL,hv])
  have h := add_lt_add h₁ h₂
  rwa [←add_div,weights] at h

lemma displaced (hL : 0 < L) (hn : L < R) (u : ℝ) (M : Masses) :
    u^2 - 2*Detection.gravity M / (R-L) < spare M L R u := by
  have h := mul_lt_mul_of_pos_left (work_below hL hn M)
    (mul_pos two_pos (positive_gravity M))
  rw [mul_one_div] at h
  exact sub_lt_sub_left h _

/-- Every success of the simpler comparison still succeeds with exactly
the same inner length, and the squared speed guarantee improves. -/
theorem from_opening (i : BoundedPair.Opening M e L f T) :
    Certificate M e L f T ∧
    Ejection.reserve (Detection.gravity M) (BoundedPair.clearance M L f)
      (radialSpeed M f) T < score M L f T := by
  have hn := sub_pos.mp (show 0 < rho M f T-L from i.start.far)
  have hg := displaced i.pos hn (radialSpeed M f T) M
  exact ⟨⟨i.short,(mul_lt_of_lt_one_left i.pos (heavy_lt M)).trans hn,
    i.start.out,(sub_pos.mpr i.start.fast).trans hg,
    i.bound.trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hg (outer_pos M)) two_pos)⟩,hg⟩

lemma Certificate.outcome (c₀ : Certificate M e L f T) (H : Journey M e D f) (ht : T ∈ D) :
    BoundedPair.Outcome D f := by
  obtain ⟨v,_,i⟩ := c₀.exit H ht
  exact ⟨i.ejected,T,L,i.length,fun t h => (i.pair _ h).le⟩

theorem detected (H : Journey M e D f) :
    BoundedPair.Outcome D f ↔ ∃ t ∈ D, Optimized M e f t := by
  constructor
  · intro h
    obtain ⟨t,ht,hi⟩ := (BoundedPair.observed_iff H).mp h
    exact ⟨t,ht,(from_opening hi.opens).1.best (H.laws t ht)⟩
  rintro ⟨t,ht,hi⟩
  exact Certificate.outcome hi H ht

theorem eventually_detected (H : Journey M e D f) :
    BoundedPair.Outcome D f ↔ ∀ᶠ t in atTop, t ∈ D ∧ Optimized M e f t := by
  refine ⟨fun h => ?_,fun h => (detected H).mpr h.exists⟩
  filter_upwards [(BoundedPair.eventual_iff H).mp h] with t ht
  exact ⟨ht.1,(from_opening ht.2.opens).1.best (H.laws t ht.1)⟩

end Tidal.Endpoint

end ThreeBody.Space
