module

public import ThreeBody.SpatialTubeResults

/-! # Physical events and the first N passes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {i n N K : ℕ}

/-- A strict visit on one particular pass. -/
def hit (φ : ℝ → ℝ) (i : ℕ) (R : ℝ) := { k : ℝ | |k| ≤ 1/100 ∧
  (Pass.atIndex i).map φ k ^ 2/4 < R }

/-- The first N local minima include one below the threshold.
Index 0 is the first, so N = 0 is the empty event. -/
def within (φ : ℝ → ℝ) (N : ℕ) (R : ℝ) := ⋃ i < N, hit φ i R

lemma iff_hit (G : Sweep (φ k) k) :
    k ∈ hit φ i R ↔ lengthAt G.f (G.date i) < R := by
  change (|k| ≤ 1/100 ∧ _ < R) ↔ (Pass.atIndex i).distance G < R
  rw [(Pass.atIndex i).distance_eq]
  exact and_iff_right G.trial.small

lemma iff_within (G : Sweep (φ k) k) :
    k ∈ within φ N R ↔ ∃ i < N, lengthAt G.f (G.date i) < R := by
  simp only [within,mem_iUnion,iff_hit G,exists_prop]

lemma enter (H : Curve φ) (hk : k ∈ hit φ i R) : k ∈ close φ R := by
  obtain ⟨G⟩ := H.pull hk.1
  have ht := (G.date_pos i).le
  exact ⟨hk.1,G.D,G.f,G.trial.run,G.date i,ht,(G.duration ht).1,(iff_hit G).mp hk⟩

lemma within_close (H : Curve φ) (N : ℕ) (R : ℝ) : within φ N R ⊆ close φ R := by
  intro k hk
  simp only [within,mem_iUnion] at hk
  obtain ⟨_,_,hi⟩ := hk
  exact enter H hi

lemma some_hit (H : Curve φ) (hR : R ≤ 1) (hk : k ∈ close φ R) :
    ∃ i, k ∈ hit φ i R := by
  obtain ⟨hd,i,hi⟩ := (open_pass H hR).mp hk
  exact ⟨i,hd,hi⟩

lemma measurable_hit (H : Curve φ) (i : ℕ) (R : ℝ) : MeasurableSet (hit φ i R) := by
  let I := Icc (-(1/100:ℝ)) (1/100)
  let f (k : ℝ) := (Pass.atIndex i).map φ k ^ 2/4
  have he : hit φ i R = I \ (I ∩ f ⁻¹' Ici R) := by
    ext k
    simp only [hit,mem_ofPred_eq,Set.mem_sdiff,mem_inter_iff,mem_preimage,mem_Ici,f,I,mem_Icc,abs_le]
    constructor
    · rintro ⟨hk,hn⟩
      exact ⟨hk,fun h => hn.not_ge h.2⟩
    rintro ⟨hk,hn⟩
    exact ⟨hk,lt_of_not_ge fun h => hn ⟨hk,h⟩⟩
  rw [he]
  have hf : ContinuousOn f I := (((Pass.atIndex i).continuous H).pow 2).div_const _
  exact measurableSet_Icc.diff (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet

lemma measurable_within (H : Curve φ) (N : ℕ) (R : ℝ) : MeasurableSet (within φ N R) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurable_hit H i R

lemma finite_within (H : Curve φ) (N : ℕ) (R : ℝ) : volume (within φ N R) ≠ ⊤ :=
  ne_top_of_le_ne_top (close_finite φ R) (measure_mono (within_close H N R))

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
