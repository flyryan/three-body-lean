module

public import ThreeBody.SpatialAliasAngle

/-! # Matching all eight measurements at a common radial rate -/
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

lemma unit_tide (hm : marker M=1) (hd : ‖d‖=1) :
    tide M (point M) d=contrast M (aspect (point M) d) := by
  have hp := apart M
  have hq := ratio_pos M
  have he := unit_field hm
  have hi := unit_size M
  rw [Fork.outside,Detection.gravity,←mass_ratio M,div_eq_iff hp.ne',one_mul] at he
  have ht : M.G*M.m₁*(1+ratioOf M)=‖point M‖^3 := by
    linear_combination M.G*M.m₁*(1+ratioOf M)*(-hi) + ‖point M‖^2*he
  rw [tide_eq hp hd,contrast,aspect]
  generalize (3*⟪point M,d⟫^2/‖point M‖^2-1)=r
  field_simp
  linear_combination r * ht

lemma unit_curvature (hm : marker M=1) (a : ℝ) :
    curvature M (point M) (a • point M)=1+2*a^2 := by
  have hp := apart M
  have he := unit_field hm
  have hi := unit_size M
  rw [Fork.outside,div_eq_iff hp.ne',one_mul] at he
  have ht : Detection.gravity M=‖point M‖^3 := by
    linear_combination -Detection.gravity M*hi + ‖point M‖^2*he
  rw [curvature_eq hp,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,mul_pow |a|,sq_abs,ht]
  field_simp
  linear_combination (1+2*a^2)*hi

namespace Pair
variable (data : Pair M N l)
include data

lemma oct (hs : Axial.signed M (point M) (pt 1)=Axial.signed N (point N) w) :
    binding M * octupole M (point M) (pt 1)=binding N * octupole N (point N) w := by
  have hf := signed_eq M (apart M) (pt 1)
  have hg := signed_eq N (apart N) w
  rw [unit_size,data.code,hs] at hf
  rw [unit_size,data.other] at hg
  linarith only [hf,hg]

lemma agree (hw : ‖w‖=1) (ha : contrast M 2=contrast N (aspect (point N) w))
    (hs : Axial.signed M (point M) (pt 1)=Axial.signed N (point N) w) (a e : ℝ) :
    Fork.seven M e (point M) (a • point M) (pt 1)=Fork.seven N e (point N) (a • point N) w ∧
    Fork.eighth M e (point M) (a • point M) (pt 1)=Fork.eighth N e (point N) (a • point N) w := by
  have ht : tide M (point M) (pt 1)=tide N (point N) w := by
    rw [unit_tide data.code (by norm_num : ‖pt 1‖=1),axial,ha,unit_tide data.other hw]
  constructor <;>
    simp only [Fork.seven,Fork.eighth,unit_size,expansion_rate,
      unit_field data.code,unit_field data.other,internal data.code,internal data.other,
      data.leading,ht,unit_curvature data.code,unit_curvature data.other,data.oct hs]

end Pair

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
