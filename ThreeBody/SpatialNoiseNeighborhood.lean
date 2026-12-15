module

public import ThreeBody.SpatialNoiseExterior

/-! # Exact measure of the complete set of velocity windows -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
def around (hp : 1 ≤ p) (r : ℝ) := windows (Curve.constant hp) r 19629 22

lemma member (hp : 1 ≤ p) :
    k ∈ around hp r ↔ ∃ n ∈ Icc 19629 19650, |k-(Curve.constant hp).contact n| ≤ r := by
  rw [around,window_iff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨n,h₁,h₂,h⟩
    exact ⟨n,⟨h₁,by omega⟩,h⟩
  rintro ⟨n,⟨h₁,h₂⟩,h⟩
  exact ⟨n,h₁,by omega,h⟩

def fraction (S : Set ℝ) := volume.real S/volume.real rightInterval

lemma fraction_le {A B : Set ℝ} (h : A ⊆ B) (hb : volume B ≠ ⊤) :
    fraction A ≤ fraction B :=
  div_le_div_of_nonneg_right (measureReal_mono h hb) measureReal_nonneg

variable (H : Signal p)
include H

theorem area (hr : 0 ≤ r) (hu : r ≤ room) :
    fraction (around H.one r) = 44*10^12*r := by
  have he : ∀ i : ℕ, 19629 ≤ i → i < 19629+22 →
      2*r < (Curve.constant H.one).contact i-(Curve.constant H.one).contact (i+1) := by
    intro i hi hj
    refine lt_of_lt_of_le ?_ ((all_levels H).adjacent (i:=i) ⟨hi,by omega⟩).1
    unfold room at hu
    linarith
  rw [fraction,around,width_right,length_exact _ _ _ hr he]
  norm_num
  ring

theorem contained (hu : r ≤ room) : around H.one r ⊆ rightInterval := by
  intro k hk
  obtain ⟨n,hn,hd⟩ := (member _).mp hk
  obtain ⟨hl,hh⟩ := inward H hn
  rw [abs_le] at hd
  change k ∈ Icc launchLow launchHigh
  constructor <;> linarith

end Tidal.Shooting.Noise

end ThreeBody.Space
