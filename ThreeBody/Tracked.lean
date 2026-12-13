module

public import ThreeBody.FlowSegment

/-! # Continuous dependence along a whole ordinary segment by compact continuation -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {P : E → Prop} {T S t r d : ℝ} {z w : ℝ → E}

variable [CompleteSpace E]

theorem FlowPiece.tracked (H : FlowPiece F P T z) (ht : 0 ≤ T)
    (hs : ∀ x, P x → ContDiffAt ℝ 1 F x) (ho : ∀ x, P x → ∀ᶠ y in 𝓝 x, P y) :
    Tracked F P z T := by
  have hc : ContinuousOn z (Icc 0 T) := fun t hu => (H t hu).2.continuousAt.continuousWithinAt
  let A := fun (t : ℝ) (w : ℝ → E) => t ∈ Icc 0 T ∧ w = z ∧ Tracked F P z t
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr ht
  refine bounded_extension (L := T) (P := A) (isCompact_Icc.image_of_continuousOn hc)
    ⟨0,z,h₀,rfl,?_⟩ ?_ ?_
  · have hp := (H 0 h₀).1
    obtain ⟨d,hd,he⟩ := flow_near (hs _ hp) (ho _ hp)
    intro R hR
    filter_upwards [he,hR] with y hy h
    obtain ⟨w,hw,hg⟩ := hy
    exact ⟨w,hw,FlowPiece.prefix (F := F) (P := P) hg hd.le,hw.symm ▸ h⟩
  · rintro t w ⟨h₁,rfl,_⟩
    exact ⟨h₁.2,t,h₁,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  have hp := (H u hu).1
  obtain ⟨d,hd,α,hα⟩ := flow_tube (hs _ hp) (ho _ hp)
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hα] with y hy
  rintro t w ⟨ht',hw,hk⟩ hy'
  subst w
  subst y
  have step (r : ℝ) (hr : r ∈ Icc t T) (h : r ≤ t+d) : Tracked F P z r := by
    have hi : r-t ∈ Icc 0 d := ⟨sub_nonneg.mpr hr.1,by linarith only [h]⟩
    refine hk.advance H hs ht'.1 hr α ?_ (hy.self_of_nhds.2 _ hi).2.2
    filter_upwards [hy] with a ha
    exact ⟨ha.1,fun s h => let H := ha.2 s ⟨h.1,h.2.trans hi.2⟩;⟨H.1,H.2.1⟩⟩
  rcases le_total T (t+d) with h|h
  · exact Or.inl (step T ⟨ht'.2,le_rfl⟩ h)
  have hl : t ≤ t+d := le_add_of_nonneg_right hd.le
  exact Or.inr ⟨z,⟨ht'.1.trans hl,h⟩,rfl,step _ ⟨hl,h⟩ le_rfl⟩

end ThreeBody.Release
