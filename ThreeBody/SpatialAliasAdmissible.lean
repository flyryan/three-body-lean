module

public import ThreeBody.SpatialAliasEscape

/-! # Separating the observation conditions from the choice of masses -/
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
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

open Ejection.Line (Inline)
open Endpoint (Border)

/-- The axial, slope and energy hypotheses alone, with no ratio restriction. -/
structure Eligible (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3)
    (t : ℝ) (d : E) : Prop extends Sight M (M.energyOf P V) D f t d where
  axis : aspect (jacobi M f t) d=2
  moving : deriv (inertiaAt M f) t ≠ 0
  sign : Decisive (inertiaAt M f) t (signature M) (Impact.internal M (M.energyOf P V) f t)
    (√(marker M)) (spinSquare M P V) ∨ Impact.internal M (M.energyOf P V) f t=0

lemma Eligible.event (j : Eligible M P V D f t d) (ha : Axial.Allowed M) :
    AxialEvent M P V D f t d := ⟨j.toSight,j.axis,j.moving,ha,j.sign⟩

lemma eligible (H : MaximalFlight M P V D f) (hp : Inline P) (hv : Inline V)
    (j : Sight M (M.energyOf P V) D f t d)
    (hi : Border M (M.energyOf P V) (radius M/2) f t) :
    Eligible M P V D f t d := by
  have he := contact_budget j.toSite hi.band (by
    have hb : 0 < Endpoint.pairProduct M/(radius M/2) := fee_pos M
    linarith only [hi.binding,hb])
  have hl : 0 < dilationAt M f t := by
    rw [j.dilation]
    exact mul_pos (mul_pos (outer_pos M) hi.out) j.radius_pos
  rw [dilationAt] at hl
  refine ⟨j,axis_tide j H hp hv,by linarith only [hl],Or.inl (Or.inl ?_)⟩
  have hn : 0 < inertiaAt M f t := j.law.apart
  rw [inline_zero M hp hv,zero_add]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) he) hn) (by norm_num)

lemma excludes (K : MaximalFlight N Q W F g) (ht : t∈F)
    (h : Eight (inertiaAt M f) t (inertiaAt N g) t)
    (hn : ¬SameOrbit M N P V Q W D F f g) :
    ¬EightAlone M P V D f t := by
  obtain ⟨z,b,hz,hb⟩ := h
  rintro ⟨z',b',hz',hu⟩
  obtain ⟨rfl,rfl⟩ := Fork.extra_unique hz hz'
  exact hn ((hu K).mp ⟨ht,hb⟩)

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
