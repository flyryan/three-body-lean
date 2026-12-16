module

public import ThreeBody.SpatialSignalFactor
public import Mathlib.Topology.Order.IntermediateValue

/-! # The image of a local clock contains a full neighborhood -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {φ : ℝ → ℝ} {x : ℝ} {s : Set ℝ}

theorem clock_map (hφ : ContinuousOn φ s) (hi : StrictMonoOn φ s)
    (hs : s ∈ 𝓝 x) : map φ (𝓝 x) = 𝓝 (φ x) := by
  refine le_antisymm (hφ.continuousAt hs) ?_
  intro A hA
  have ha : φ ⁻¹' A ∈ 𝓝 x := hA
  obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs ha)
  obtain ⟨a,hla,hax⟩ := exists_between hl
  obtain ⟨b,hxb,hbu⟩ := exists_between hu
  have hab : a ≤ b := (hax.trans hxb).le
  have hm : Icc a b ⊆ s ∩ φ ⁻¹' A := fun _ h => hh ⟨hla.trans_le h.1,h.2.trans_lt hbu⟩
  have hm' := hm.trans inter_subset_left
  have ha' := hm' (left_mem_Icc.mpr hab)
  have hb' := hm' (right_mem_Icc.mpr hab)
  have hx := mem_of_mem_nhds hs
  apply mem_of_superset (Ioo_mem_nhds (hi ha' hx hax) (hi hx hb' hxb))
  rw [←ContinuousOn.image_Ioo_of_strictMonoOn hab (hφ.mono hm') (hi.mono hm')]
  rintro _ ⟨t,ht,rfl⟩
  exact (hm (Ioo_subset_Icc_self ht)).2

/-- A possibly singular observation is analytic after a positive integral
power change of variable, whose image covers a neighborhood on both sides. -/
def Branched (f : ℝ → ℝ) (t : ℝ) :=
  ∃ n : ℕ, n ≠ 0 ∧ map (fun u : ℝ => u^n) (𝓝 0) = 𝓝 0 ∧
    AnalyticAt ℝ (fun u : ℝ => f (t + u^n)) 0

end ThreeBody.Space.Signal
