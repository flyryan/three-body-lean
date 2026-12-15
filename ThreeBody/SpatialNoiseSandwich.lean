module

public import ThreeBody.SpatialNoiseThreshold

/-! # Two explicit sets bounding a finite target under correlated input errors -/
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
def event (u v : ℝ → ℝ) (R : ℝ) :=
  {k ∈ rightInterval | v k ∈ close (fun _ => u k) R}

variable (H : Signal p)
include H

theorem inner (h : Perturb p d u v) (hd : d ≤ room)
    (hr : r-d ≤ room) (he : 254/1000*r^2 < R) :
    around H.one (r-d) ⊆ event u v R := by
  intro k hk
  have hs := contained H hr hk
  obtain ⟨i,_,hi⟩ := (member _).mp hk
  refine ⟨hs,below_if (n:=i) (h k hs).1 (valid hd h hs) ?_ he⟩
  have hh := nearby H.one h hs i
  have hx := abs_sub_abs_le_abs_sub (v k-(Curve.constant (h k hs).1).contact i)
    (k-(Curve.constant H.one).contact i)
  linarith only [hh,hx,hi]

theorem outer (h : Perturb p d u v) (hR : R ≤ 1) (hs : 0 ≤ s)
    (hu : s+d ≤ room) (he : R ≤ 246/1000*s^2) :
    event u v R ⊆ around H.one (s+d) := by
  rintro k ⟨hk,hm⟩
  obtain ⟨i,hi⟩ := only_if (h k hk).1 hm hR hs he
  have hh := nearby H.one h hk i
  rw [abs_sub_comm] at hh
  have hx := abs_sub_abs_le_abs_sub (k-(Curve.constant H.one).contact i)
    (v k-(Curve.constant (h k hk).1).contact i)
  have ht : |k-(Curve.constant H.one).contact i| ≤ s+d := by linarith only [hh,hx,hi]
  exact (member _).mpr ⟨i,exclusion H hk (ht.trans hu),ht⟩

theorem finite_bound (h : Perturb p d u v) (hd : 0 ≤ d)
    (hR : R ≤ 1) (hr : d ≤ r) (hs : r ≤ s) (hu : s+d ≤ room)
    (hi : 254/1000*r^2 < R) (ho : R ≤ 246/1000*s^2) :
    44*10^12*(r-d) ≤ fraction (event u v R) ∧
      fraction (event u v R) ≤ 44*10^12*(s+d) := by
  have hh : r-d ≤ room := by linarith only [hd,hs,hu]
  rw [←area H (sub_nonneg.mpr hr) hh,←area H (add_nonneg (hd.trans (hr.trans hs)) hd) hu]
  have ht := outer H h hR (hd.trans (hr.trans hs)) hu ho
  have hf : volume (event u v R) ≠ ⊤ := ne_top_of_le_ne_top
    (finite_windows (Curve.constant H.one) (s+d) 19629 22) (measure_mono ht)
  exact ⟨fraction_le (inner H h (by linarith only [hd,hr,hs,hu]) hh hi) hf,
    fraction_le ht (finite_windows (Curve.constant H.one) (s+d) 19629 22)⟩

end Tidal.Shooting.Noise

end ThreeBody.Space
