module

public import ThreeBody.Tracked
public import ThreeBody.FirstContact

/-! # Every fixed stretch before first alignment varies continuously with the release -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

theorem phase_near {z : State E} (h : triangle z.1) : ∀ᶠ y in 𝓝 z, triangle y.1 :=
  (continuous_fst.tendsto z).eventually (nearby_triangle h)

lemma tracking [CompleteSpace E] {z : ℝ → State E} (ht : 0 ≤ T)
    (H : FlowPiece (field M) (fun s => triangle s.1) T z) :
    Tracked (field M) (fun s => triangle s.1) z T :=
  H.tracked ht (fun _ h => field_smooth M h) (fun _ h => phase_near h)

theorem Drop.track [CompleteSpace E] (H : Drop M T q v)
    {R : State E → Prop} (h : ∀ᶠ y in 𝓝 (phase q v T), R y) :
    ∀ᶠ X in 𝓝 (q 0), ∃ p w, p 0 = X ∧ Drop M T p w ∧ R (phase p w T) := by
  have hc : FlowPiece (field M) (fun s => triangle s.1) T (phase q v) :=
    fun t ht => ⟨H.rank t ht,H.own.motion t ht⟩
  have hp : Tendsto (fun X => (X,(0 : Bodies E))) (𝓝 (q 0)) (𝓝 (phase q v 0)) := by
    rw [show phase q v 0 = (q 0,0) by simp [phase,H.rest]]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hp.eventually (tracking H.time.le hc R h)] with X hX
  obtain ⟨z,hz,G,he⟩ := hX
  exact ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst hz,
    ⟨H.time,congrArg Prod.snd hz,fun t ht => (G t ht).1,
      fun t ht => (G t ht).2.fst,fun t ht => (G t ht).2.snd⟩,he⟩

end ThreeBody.Release
