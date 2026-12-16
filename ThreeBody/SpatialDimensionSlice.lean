module

public import ThreeBody.SpatialDimensionInverse

/-! # Fixing one observation costs at most one dimension -/
@[expose] public section
noncomputable section
open Set Filter Metric Module
open scoped Topology
namespace ThreeBody.MeasurementDimension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {x : E} {f : E → ℝ} {L : E →L[ℝ] ℝ}

abbrev plane (L : E →L[ℝ] ℝ) := LinearMap.ker L.toLinearMap

lemma loses_at_most_one (L : E →L[ℝ] ℝ) :
    finrank ℝ E ≤ finrank ℝ (plane L)+1 := by
  have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  have h' := (LinearMap.range L.toLinearMap).finrank_le
  rw [finrank_self] at h'
  unfold plane
  omega

/-- There is an injective smooth patch on which a regular scalar
measurement is constant. It has codimension one. -/
theorem slice (ho : IsOpen U) (hx : x∈U) (hf : ContDiffAt ℝ 1 f x)
    (hd : HasFDerivAt f L x) (hl : L≠0) :
    ∃ (V : Set (plane L)) (j : plane L → E),
      IsOpen V ∧ V.Nonempty ∧ MapsTo j V U ∧ InjOn j V ∧
      (∀ z∈V, ContDiffAt ℝ 1 j z) ∧ ∀ z∈V, f (j z)=f x := by
  obtain ⟨v,hv⟩ := vector hl
  let F := straighten L v f
  obtain ⟨g,hg,hs,hr⟩ := inverse_chart hf hd v
  let A : plane L → E := fun z => F x+z.val
  have he : A 0=F x := by simp [A]
  have ha (z : plane L) : ContDiffAt ℝ 1 A z :=
    contDiffAt_const.add (plane L).subtypeL.contDiff.contDiffAt
  have h₀ : Tendsto A (𝓝 0) (𝓝 (F x)) := he ▸ (ha 0).continuousAt.tendsto
  have ht : ∀ᶠ z in 𝓝 (0 : plane L),
      g (A z)∈U ∧ ContDiffAt ℝ 1 g (A z) ∧ F (g (A z))=A z := by
    have hm : ∀ᶠ y in 𝓝 (F x), g y∈U :=
      hs.continuousAt.tendsto (ho.mem_nhds (by rwa [hg]))
    have hh := hs.eventually (by exact_mod_cast ENat.one_ne_top)
    exact h₀.eventually (hm.and (hh.and hr))
  obtain ⟨V,hV,hopen,hzero⟩ := _root_.mem_nhds_iff.mp ht
  refine ⟨V,g ∘ A,hopen,⟨0,hzero⟩,fun _ h => (hV h).1,?_,
    fun z h => (hV h).2.1.comp z (ha z),?_⟩
  · intro y hy z hz h
    have eq : A y=A z := (hV hy).2.2.symm.trans
      ((congrArg F h).trans (hV hz).2.2)
    exact Subtype.ext (add_left_cancel eq)
  intro z hz
  change f (g (A z))=f x
  have hu : L z.val=0 := z.property
  rw [←component hv f (g (A z))]
  change L (F (g (A z)))=f x
  rw [(hV hz).2.2,show A z=F x+z.val by rfl,map_add,hu,add_zero]
  exact component hv f x

end ThreeBody.MeasurementDimension
