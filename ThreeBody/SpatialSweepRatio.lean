module

public import ThreeBody.SpatialSweepContact

/-! # How a changing squared direction cosine forces the mass ratio -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


theorem Site.fifteen_data (j : Sight M e D f t d) (k : Sight N e F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hm : marker M=marker N) (h : Jet 15 (inertiaAt M f) t (inertiaAt N g) t) :
    ∃ α, DuoPlus M N e D f d F g w t α := by
  obtain ⟨α,ha,hb⟩ := positive_cube (one_div_pos.mpr (sig_pos M))
  exact ⟨α,⟨j,k,recordAt H (regular_launch H) j.here,recordAt K (regular_launch K) k.here,
    h.mono (by decide),hm,ha,hb⟩,h⟩

lemma Sight.no_last (j : Sight M e D f t d) (hv : j.cell.turn≠0) :
    ¬LastTie M (jacobi M f t) (deriv (jacobi M f) t) d := by
  obtain ⟨ha,hb⟩ := j.cell_turn.mp hv
  rintro (⟨_,hc,_⟩ | ⟨_,hc,hd⟩)
  · exact ha hc
  apply hb
  have hx := j.radius_pos
  unfold Sweep.angular
  unfold Nodal at hc
  unfold oddSlope H3 at hd
  field_simp
  linear_combination hd/3 - ⟪deriv (jacobi M f) t,d⟫/2 * hc

namespace DuoPlus
variable (l : DuoPlus M N e D f d F g w t α)
include l

theorem positive_ratio (hv : l.j.cell.turn≠0) (ht : 0 ≤ l.j.cell.second) :
    ratioOf M=ratioOf N := by
  rcases Sweep.Cell.high ht hv l.cell_second l.cell_turn l.cell_third l.cell_skew with ha|⟨ha,hb⟩
  · exact l.field_ratio ha
  have hm := Sweep.balanced M _ _ l.j.radius_pos ha
  have hn := Sweep.balanced N _ _ l.k.radius_pos hb
  exact le_antisymm (ratio_le hm l.residue l.outer)
    (ratio_le hn l.residue.symm l.outer.symm)

theorem ratio_or_level
    (hq : quarticRate M (jacobi M f t) (deriv (jacobi M f) t) d =
      quarticRate N (jacobi N g t) (deriv (jacobi N g) t) w) :
    ratioOf M=ratioOf N ∨ l.j.cell.turn=0 := by
  by_cases hv : l.j.cell.turn=0
  · exact Or.inr hv
  left
  rcases le_total 0 l.j.cell.second with ht|ht
  · exact l.positive_ratio hv ht
  exact l.field_ratio (Sweep.Cell.low ht hv l.cell_second l.cell_turn l.cell_fourth
    (l.cell_rate.mpr hq))

theorem level_rate (hv : l.j.cell.turn=0) :
    quarticRate M (jacobi M f t) (deriv (jacobi M f) t) d =
      quarticRate N (jacobi N g t) (deriv (jacobi N g) t) w := by
  rw [←l.cell_rate,l.j.cell.level hv,l.k.cell.level (l.cell_turn.symm.trans hv)]

end DuoPlus

end ThreeBody.Space.Tidal.LongRange.Impact
