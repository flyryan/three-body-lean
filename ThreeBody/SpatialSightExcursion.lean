module

public import ThreeBody.SpatialSightInclination

/-! # A quantitative excursion of the projected internal velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
def sideOn (X Y : ℝ → E) (W : E) :=
  99/100 * ‖moment (X 0) (Y 0)‖ ≤ ‖moment (unitEdge W) (moment (X 0) (Y 0))‖

variable (g : Comparison M f X Y W T)
include g

lemma oblique (h : sideOn X Y W) : moment (unitEdge W) (moment (X 0) (Y 0)) ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (by norm_num) (area_pos g)).trans_le h)

theorem excursion (hp : sideOn X Y W)
    (hb : ‖moment (X 0) (Y 0)‖ ≤ b)
    (hu : 0 < u) (hc : u*b ≤ 99/100*gm M) :
    ∃ s t, 2*u ≤ ⟪unitEdge W,Y t⟫-⟪unitEdge W,Y s⟫ := by
  obtain ⟨s,t,_,_,hw⟩ := width g (oblique g hp)
  have hj := area_pos g
  have he := (mul_le_mul_of_nonneg_left hb hu.le).trans hc
  refine ⟨s,t,?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hj)
  rw [hw]
  unfold sideOn at hp
  linarith only [mul_le_mul_of_nonneg_right he hj.le,
    mul_le_mul_of_nonneg_left hp (gm_pos M).le]

theorem large_projection (hp : sideOn X Y W)
    (hb : ‖moment (X 0) (Y 0)‖ ≤ b)
    (hu : 0 < u) (hc : u*b ≤ 99/100*gm M) :
    (∃ t, ⟪unitEdge W,Y t⟫ ≤ -u) ∨ (∃ t, u ≤ ⟪unitEdge W,Y t⟫) := by
  obtain ⟨s,t,hs⟩ := excursion g hp hb hu hc
  rcases le_or_gt ⟪unitEdge W,Y s⟫ (-u) with h|h
  · exact .inl ⟨s,h⟩
  exact .inr ⟨t,by linarith only [h,hs]⟩

lemma moving (hp : sideOn X Y W) {i : Side} (hk : k ≠ 0)
    (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) :
    ¬ settles (change f i) ∧ ¬ settles (fun t => |change f i t|) := by
  obtain ⟨ha,hb⟩ := criterion g hs hk
  exact ⟨mt ha.mp (oblique g hp),mt hb.mp (oblique g hp)⟩

end Tidal.Sight

end ThreeBody.Space
