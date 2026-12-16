module

public import ThreeBody.SpatialSweepCell

/-! # The common field strengths and rates read at a contact -/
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


def Sight.cell (j : Sight M e D f t d) :=
  Sweep.cell M (deriv (jacobi M f) t) d j.radius_pos

lemma Sight.cell_field (j : Sight M e D f t d) :
    j.cell.A*(1+ratioOf M)=Impact.exterior M (f t)/inertiaAt M f t := by
  have hx := j.radius_pos
  have ho := outer_pos M
  rw [j.exterior_at,j.inertia,Detection.gravity,←mass_ratio]
  change M.G*M.m₁/‖jacobi M f t‖^3*(1+ratioOf M)=_
  field_simp

lemma Sight.cell_turn (j : Sight M e D f t d) :
    j.cell.turn≠0 ↔ ⟪jacobi M f t,d⟫≠0 ∧
      Sweep.angular (jacobi M f t) (deriv (jacobi M f) t) d ≠ 0 := by
  rw [Sweep.Cell.turn,ne_eq,mul_eq_zero,mul_eq_zero,
    or_iff_right j.cell.ha.ne',not_or]
  exact and_congr ((div_ne_zero_iff (a:=⟪jacobi M f t,d⟫)).trans (and_iff_left j.radius_pos.ne')) Iff.rfl

namespace Duo
variable (l : Duo M N e D f d F g w t α)
include l

lemma field_ratio (ha : l.j.cell.A=l.k.cell.A) : ratioOf M=ratioOf N := by
  have he := l.j.cell_field
  rw [l.field,l.sizes,←l.k.cell_field,ha] at he
  exact add_left_cancel (mul_left_cancel₀ l.k.cell.ha.ne' he)

lemma radial_factor :
    ⟪jacobi M f t,deriv (jacobi M f) t⟫/‖jacobi M f t‖^2 =
    ⟪jacobi N g t,deriv (jacobi N g) t⟫/‖jacobi N g t‖^2 := l.ratio

lemma cell_second : l.j.cell.second=l.k.cell.second := by
  rw [Sight.cell,Sight.cell,Sweep.second _ _ _ _ l.j.unit,Sweep.second _ _ _ _ l.k.unit]
  exact l.tides

lemma cell_turn : l.j.cell.turn=l.k.cell.turn := by
  apply mul_left_cancel₀ (by norm_num : (6:ℝ)≠0)
  have hs := l.cell_second
  unfold Sight.cell at hs ⊢
  rw [Sweep.turn,Sweep.turn,l.nine.rate l.j l.k,l.radial_factor,hs]

lemma cell_third : l.j.cell.third=l.k.cell.third := by
  rw [Sight.cell,Sight.cell,Sweep.third,Sweep.third,l.core,l.octupoles]

end Duo

namespace DuoPlus
variable (l : DuoPlus M N e D f d F g w t α)
include l

lemma cell_skew : l.j.cell.skew=l.k.cell.skew := by
  have hh : Fork.rotatedSkew M (jacobi M f t) (deriv (jacobi M f) t) d =
      Fork.rotatedSkew N (jacobi N g t) (deriv (jacobi N g) t) w := l.skew_eq
  have hs := l.cell_third
  apply mul_left_cancel₀ (by norm_num : (3:ℝ)≠0)
  unfold Sight.cell at hs ⊢
  rw [Sweep.skew,Sweep.skew,hh,l.radial_factor,hs]

lemma cell_fourth : l.j.cell.fourth=l.k.cell.fourth := by
  rw [Sight.cell,Sight.cell,Sweep.fourth,Sweep.fourth,l.quartic_eq]

lemma cell_rate : l.j.cell.rate=l.k.cell.rate ↔
    quarticRate M (jacobi M f t) (deriv (jacobi M f) t) d =
    quarticRate N (jacobi N g t) (deriv (jacobi N g) t) w := by
  have hs := l.cell_fourth
  rw [←mul_right_inj' (by norm_num : (20:ℝ)≠0)]
  unfold Sight.cell at hs ⊢
  rw [Sweep.rate,Sweep.rate,l.radial_factor,hs]
  simp

end DuoPlus

end ThreeBody.Space.Tidal.LongRange.Impact
