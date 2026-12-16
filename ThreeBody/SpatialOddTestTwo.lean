module

public import ThreeBody.SpatialOddTestDisk

/-! # Two arbitrary odd readings can simultaneously vanish on an asymmetric motion -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


open Metric
variable {m : ℕ}

/-- This disk contains no time-symmetric records. Its restriction to
the unit circle changes the signs of all odd observations at once. -/
lemma signal_odd {z₀ : ℂ} (hz : z₀∈sphere 0 1) (hn : n%2=1) :
    record (family (-z₀)) n= -record (family z₀) n := by
  rw [reflection_circle hz]
  exact odd (safe (sphere_subset_ball (by norm_num : (1:ℝ)<2) hz)).valid hn

theorem zeros (hm : m%2=1) (hn : n%2=1) :
    ∃ i : Data, Possible i ∧ i.p^2 < i.V ∧ Broken (record i) ∧
      record i m=0 ∧ record i n=0 := by
  let f : ℂ → ℂ := fun z => ⟨record (family z) m,record (family z) n⟩
  have hc : Continuous f := by
    have he : f=fun z : ℂ => (record (family z) m : ℂ) +
        (record (family z) n : ℂ)*Complex.I := by
      funext z
      apply Complex.ext <;> simp [f]
    rw [he]
    exact (Complex.continuous_ofReal.comp (reading m)).add
      ((Complex.continuous_ofReal.comp (reading n)).mul continuous_const)
  have h (z : ℂ) (hz : z∈sphere 0 1) : f (-z)= -f z :=
    Complex.ext (signal_odd hz hm) (signal_odd hz hn)
  obtain ⟨z,hz,he⟩ := PlaneMap.odd_zero one_pos (by norm_num : (1:ℝ)<2) hc.continuousOn h
  have hs := safe hz
  exact ⟨family z,hs.valid,(sq hs.1).trans_lt (by norm_num [family,shape]),
    hs.broken,congrArg Complex.re he,congrArg Complex.im he⟩

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
