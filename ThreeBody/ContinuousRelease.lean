module

public import ThreeBody.UniformFlow
public import ThreeBody.NewtonDrop

/-! # The release map is continuous at a common small positive time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

theorem continuous_release [CompleteSpace E] (M : Masses) (hq : triangle Q)
    {P : State E → Prop} (hp : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), P z) :
    ∃ T : ℝ, 0 < T ∧ ∃ f : Bodies E → ℝ → State E, ContinuousAt (fun X => f X T) Q ∧
      ∀ᶠ X in 𝓝 Q, (f X 0).1 = X ∧
        Drop M T (fun t => (f X t).1) (fun t => (f X t).2) ∧ ∀ t ∈ Icc 0 T, P (f X t) := by
  have hq' : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), triangle z.1 :=
    (continuous_fst.tendsto (Q,(0:Bodies E))).eventually (nearby_triangle hq)
  obtain ⟨T,hT,α,hα,h⟩ := flow_family (field_smooth M hq) (hq'.and hp)
  have hpair : Tendsto (fun X : Bodies E => (X,(0:Bodies E))) (𝓝 Q) (𝓝 (Q,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨T,hT,fun X => α (X,0),hα.tendsto.comp hpair,?_⟩
  filter_upwards [hpair.eventually h] with X hX
  exact ⟨congrArg Prod.fst hX.1,⟨hT,congrArg Prod.snd hX.1,fun t ht => (hX.2 t ht).1.1,
    fun t ht => (hX.2 t ht).2.fst,fun t ht => (hX.2 t ht).2.snd⟩,
    fun t ht => (hX.2 t ht).1.2⟩

end ThreeBody.Release
