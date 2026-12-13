module

public import ThreeBody.FlyCalm

/-! # The escaping velocity has a nonzero vector limit on each end -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

theorem Future.limit (Z : Future z) (G : Leaving (z 0)) :
    ∃ V : ℂ, 1/5 ≤ V.im ∧ Tendsto (speed ∘ z) atTop (𝓝 V) := by
  have hh := (Z.diverges G).const_div_atTop 60
  have hc : CauchySeq (speed ∘ z) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨S,hS,hs⟩ := ((eventually_ge_atTop 0).and (hh.eventually (gt_mem_nhds hε))).exists
    exact ⟨S,fun t ht => ((Z.part t).speed_difference G hS ht).trans_lt hs⟩
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨V,?_,hV⟩
  apply ge_of_tendsto ((Complex.imCLM.continuous.tendsto V).comp hV)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ((Z.part t).stay G (right_mem_Icc.mpr ht)).1

lemma Sails.limit (Z : Sails d z) :
    ∃ V : ℂ, 0 < V.im ∧ Tendsto (speed ∘ z) atTop (𝓝 V) := by
  obtain ⟨S,_,w,W,G,hw⟩ := Z.tail
  obtain ⟨V,hV,h⟩ := W.limit G
  have ht : Tendsto (fun t : ℝ => t-S) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-S) tendsto_id).congr'
      (Eventually.of_forall fun t => (sub_eq_add_neg t S).symm)
  refine ⟨V,lt_of_lt_of_le (by norm_num) hV,?_⟩
  simpa only [Function.comp_def,hw,add_sub_cancel] using h.comp ht

lemma Voyage.incoming (Z : Voyage d z) :
    ∃ V : ℂ, 0 < V.im ∧ Tendsto (speed ∘ z) atBot (𝓝 V) := by
  obtain ⟨V,hV,h⟩ := Z.back.limit
  refine ⟨V,hV,?_⟩
  simpa only [Function.comp_def,neg_neg,speed,mirror] using
    h.comp (tendsto_neg_atBot_atTop (G := ℝ))

end ThreeBody.Release.Escape.Lift
