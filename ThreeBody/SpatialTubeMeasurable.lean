module

public import ThreeBody.SpatialTubeEncounter

/-! # Measurability and agreement for every physical flight -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
open BoundedPair (lengthAt)
open Tilt (mass)
open Depth (Pass)
variable (H : Curve φ) {R : ℝ}

include H

/-- The first visit could be arbitrarily late. Countably many continuous
measurements suffice, including contacts. -/
theorem measurable_close (hR : R ≤ 1) : MeasurableSet (close φ R) := by
  let I := Icc (-(1/100:ℝ)) (1/100)
  let f (n : ℕ) (k : ℝ) := (Pass.atIndex n).map φ k ^ 2/4
  have he : close φ R = ⋃ n, I \ (I ∩ (f n) ⁻¹' Ici R) := by
    ext k
    rw [open_pass H hR,mem_iUnion]
    simp only [Set.mem_sdiff,mem_inter_iff,mem_preimage,mem_Ici,f,I,mem_Icc,abs_le]
    constructor
    · rintro ⟨hk,n,hn⟩
      exact ⟨n,hk,fun h => hn.not_ge h.2⟩
    rintro ⟨n,hk,hn⟩
    exact ⟨hk,n,lt_of_not_ge fun h => hn ⟨hk,h⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => measurableSet_Icc.diff ?_
  have hf : ContinuousOn (f n) I :=
    (((Pass.atIndex n).continuous H).pow 2).div_const _
  exact (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet

/-- Equivalent description, valid for any maximal flight with that launch. -/
lemma every_flight {D : Set ℝ} {f : ℝ → Triple3} (hk : |k| ≤ 1/100) (hR : R ≤ 1)
    (run : MaximalFlight mass Tilt.initial (Tilt.velocity (φ k) k) D f) :
    k ∈ close φ R ↔ ∃ t ≥ 0, t ∈ D ∧ lengthAt f t < R := by
  constructor
  · intro h
    obtain ⟨_,n,hn⟩ := (open_pass H hR).mp h
    have F : Trial (φ k) k D f := ⟨run,H.fast k,hk⟩
    obtain ⟨α,hα⟩ := F.exists_ray
    let G : Sweep (φ k) k := ⟨D,f,α,F,hα⟩
    have ht := (G.date_pos n).le
    refine ⟨G.date n,ht,(G.duration ht).1,?_⟩
    change (Pass.atIndex n).distance G < R
    rw [(Pass.atIndex n).distance_eq]
    exact hn
  exact fun h => ⟨hk,D,f,run,h⟩

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
