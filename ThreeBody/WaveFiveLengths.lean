module

public import ThreeBody.WaveFiveCenters

/-! # Two certified fractions of the nominal launch interval -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Reduce.Five
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
variable {p q k l r t : ℝ} {n : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
open Moments
variable {φ : ℝ → ℝ} {g : Curve φ} {m : ℕ}

lemma measurable_near (g : Curve φ) (m : ℕ) : MeasurableSet (nearSet g m) :=
  measurable_windows ..

lemma measurable_far (g : Curve φ) (m : ℕ) : MeasurableSet (farSet g m) :=
  measurableSet_Icc.diff (measurable_windows ..)

lemma width_right : volume.real rightInterval = 1/10^12 := by
  norm_num [rightInterval,Real.volume_real_Icc]

theorem usually_far (g : Curve φ) (m : ℕ) :
    999/1000 < volume.real (farSet g m) / volume.real rightInterval := by
  have hi : volume interiorLaunches ≠ ⊤ := measure_Icc_lt_top.ne
  have hs := measureReal_sdiff_add_inter (measurable_windows g (213/10^19) m 22) hi
  have hu : volume.real (interiorLaunches ∩ windows g (213/10^19) m 22) ≤ 2*(213/10^19)*22 := by
    have hh := length_upper g m 22 (show (0:ℝ) ≤ 213/10^19 by norm_num)
    simp only [Nat.cast_ofNat] at hh
    exact le_trans (measureReal_mono inter_subset_right (finite_windows g _ m 22)) hh
  have h₂ : volume.real interiorLaunches = 9999574/10^19 := by
    norm_num [interiorLaunches,Real.volume_real_Icc]
  rw [width_right,lt_div_iff₀ (by norm_num)]
  unfold farSet
  linarith

theorem sometimes_near (h : Levels g low highK m n) :
    volume.real (nearSet g m)/volume.real rightInterval = 7106/10^7 := by
  have he : ∀ i : ℕ, m+1 ≤ i → i < m+1+19 →
      2*(187/10^19) < g.contact i-g.contact (i+1) := by
    intro i hi hi'
    exact lt_trans (by norm_num) (adjacent_small h (i:=i) (by omega) (by omega))
  rw [nearSet,width_right,length_exact g (m+1) 19 (by norm_num) he]
  norm_num

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
