module

public import ThreeBody.WaveFiveWindows

/-! # Two large sets of launches with opposite answers at a fixed distance -/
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
variable {φ : ℝ → ℝ} {g : Curve φ} {m i : ℕ}

/-- Central windows around 19 consecutive interior collision velocities. -/
def nearSet (g : Curve φ) (m : ℕ) := windows g (187/10^19) (m+1) 19

/-- The launch interval after trimming both ends and at most 22 windows. -/
def farSet (g : Curve φ) (m : ℕ) := interiorLaunches \ windows g (213/10^19) m 22

lemma adjacent_small (h : Levels g low highK m n) (hi : m ≤ i) (hi' : i ≤ m+19) :
    1/10^14 < g.contact i - g.contact (i+1) := by
  have hh := h.count
  exact lt_of_lt_of_le (by norm_num) (h.adjacent (i:=i) ⟨hi,by omega⟩).1

theorem near_inside (h : Levels g low highK m n) : nearSet g m ⊆ interiorLaunches := by
  intro k hk
  obtain ⟨i,hm,hi,hk⟩ := (window_iff g (m+1) 19).mp hk
  have hn := h.count
  have hl := ((h.exact (i+1)).mpr ⟨by omega,by omega⟩).1
  have hu := ((h.exact (i-1)).mpr ⟨by omega,by omega⟩).2
  have h₁ := adjacent_small h (i:=i) (by omega) (by omega)
  have h₂ := adjacent_small h (i:=i-1) (by omega) (by omega)
  rw [show i-1+1=i by omega] at h₂
  rw [abs_le] at hk
  unfold low at hl
  unfold highK at hu
  unfold interiorLaunches
  constructor <;> linarith

theorem far_away (h : Levels g low highK m n) (hk : k ∈ farSet g m) (i : ℕ) :
    213/10^19 ≤ |k-g.contact i| := by
  have hi := hk.1
  rw [interiorLaunches,mem_Icc] at hi
  by_contra! hs
  have hb : g.contact i ∈ Icc low highK := by
    rw [abs_lt] at hs
    unfold low highK
    constructor <;> linarith
  have ho := (h.exact i).mp hb
  have hn := h.count
  exact hk.2 ((window_iff g m 22).mpr ⟨i,ho.1,by have := ho.2;omega,hs.le⟩)

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
