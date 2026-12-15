module

public import ThreeBody.SpatialKeplerLinear

/-! # A period and error estimates for the unique limiting motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {l : Ellipse} {K : ℝ} {X Y : ℝ → E}

lemma Aligned.energy (h : Aligned M f K l) (a : Departure M f) :
    Tracks 3 (fun t => specific M (f t) (deriv f t)) (fun _ => -(K^2/2)) := by
  have hs := h.speed.mul h.speed a.scales.1 (fixed K)
  refine (hs.error.const_mul (-(1/2))).eq ?_
  filter_upwards [a.root_id] with t ht
  rw [←sq,ht]
  ring

/-- A single limiting two-body solution, with a period and rates.
Only the functions are unique. The axes used to display them need
not be intrinsic coordinates. -/
structure Resolved (M : Masses) (f : ℝ → Triple3) (K : ℝ) (l : Ellipse) : Prop where
  scale : 0 < K
  law : Binary (gm M) (l.position (gm M) K) (l.velocity (gm M) K) (2*π/(K^3/gm M))
  energy : Tracks 3 (fun t => specific M (f t) (deriv f t)) (fun _ => -(K^2/2))
  position : Tracks 2 (innerPos f) (l.position (gm M) K)
  velocity : Tracks 2 (innerVel f) (l.velocity (gm M) K)

lemma Resolved.matching (h : Resolved M f K l) :
    Asymptote M f (l.position (gm M) K) (l.velocity (gm M) K) :=
  ⟨⟨_,h.law⟩,h.position.error.limit (by decide)⟩

lemma Resolved.only (h : Resolved M f K l) (g : Asymptote M f X Y) :
    X = l.position (gm M) K ∧ Y = l.velocity (gm M) K :=
  g.unique h.matching

theorem Departure.resolve (a : Departure M f) :
    ∃ K : ℝ, ∃ l : Ellipse, Resolved M f K l := by
  obtain ⟨K,l,h⟩ := a.alignment
  obtain ⟨hx,hy⟩ := h.spatial_motion a
  exact ⟨K,l,h.pace,l.binary (gm_pos M) h.pace,h.energy a,hx,hy⟩

/-- One orbit even if a candidate is required to match only in position
with no prescribed rate. -/
theorem Departure.unique (a : Departure M f) :
    ∃! Z : (ℝ → E) × (ℝ → E), Asymptote M f Z.1 Z.2 := by
  obtain ⟨K,l,h⟩ := a.resolve
  refine ⟨(_, _),h.matching,?_⟩
  intro Z hz
  exact Prod.ext (h.only hz).1 (h.only hz).2

end Tidal.Scattering

end ThreeBody.Space
