module

public import ThreeBody.WaveFiveDates
public import ThreeBody.SpatialTubeLength

/-! # How the collision settings move with the speed of the escaping body -/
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
/-- The same bound holds at every numbered pass. The two compared
launches are the exact collision velocities for that pass. -/
theorem contact_speed (hp : 1 ≤ p) (hq : 1 ≤ q) (n : ℕ) :
    384 * |(Curve.constant hp).contact n - (Curve.constant hq).contact n| ≤ |p-q| := by
  let g := Curve.constant hp
  let h := Curve.constant hq
  obtain ⟨F⟩ := g.pull (g.index n).1
  obtain ⟨G⟩ := h.pull (h.index n).1
  let d := |g.contact n-h.contact n|
  have hu : |p-q| ≤ 3*max d (|p-q|/3) := by
    linarith only [le_max_right d (|p-q|/3)]
  have hx := (F.compare G n (le_max_left d (|p-q|/3)) hu).1
  rw [g.root F,h.root G,sub_self,zero_sub,abs_neg] at hx
  change d ≤ max d (|p-q|/3)/128 at hx
  change 384*d ≤ |p-q|
  rcases le_total d (|p-q|/3) with hle|hge
  · rw [max_eq_right hle] at hx;linarith
  rw [max_eq_left hge] at hx
  linarith [abs_nonneg (p-q)]

def rightInterval : Set ℝ := Icc (-(18031526/10^13)) (-(18031516/10^13))
def interiorLaunches : Set ℝ :=
  Icc (-(18031526/10^13)+213/10^19) (-(18031516/10^13)-213/10^19)

lemma smaller : interiorLaunches ⊆ rightInterval := by
  intro k hk
  rw [interiorLaunches,mem_Icc] at hk
  unfold rightInterval
  constructor <;> linarith

lemma rounded (hk : k ∈ interiorLaunches) (hl : |l-k| ≤ 1/10^18) :
    l ∈ rightInterval := by
  rw [interiorLaunches,mem_Icc] at hk
  rw [abs_le] at hl
  unfold rightInterval
  constructor <;> linarith

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
