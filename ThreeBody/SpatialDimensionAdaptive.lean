module

public import ThreeBody.SpatialDimensionHistory

/-! # A dimension bound for arbitrary adaptive smooth scalar measurements -/
@[expose] public section
noncomputable section
open Set Filter Metric Module
open scoped Topology
namespace ThreeBody.MeasurementDimension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {x : E} {f : E → ℝ} {L : E →L[ℝ] ℝ}

/-- Fewer scalar observations than free parameters always leave
an injective continuous curve of indistinguishable points. Each new
measurement need only be C¹ for its own fixed history of answers. -/
theorem adaptive (m : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {U : Set E} {F : List ℝ → E → ℝ} (past : List ℝ),
      m < finrank ℝ E → IsOpen U → U.Nonempty → Smooth F U → Shared F U past m := by
  induction m with
  | zero =>
    intro E _ _ _ U F past hd ho hu _
    exact start ho hu hd
  | succ m ih =>
    intro E _ _ _ U F past hd ho hu hf
    by_cases h : ∃ x ∈ U, fderiv ℝ (F past) x ≠ 0
    · obtain ⟨x,hx,hl⟩ := h
      have hs := hf past x hx
      obtain ⟨V,j,hV,hn,hm,hj,hc,he⟩ := slice ho hx hs
        (hs.differentiableAt one_ne_zero).hasFDerivAt hl
      have hc' : ContinuousOn j V :=
        fun z hz => (hc z hz).continuousAt.continuousWithinAt
      apply extend hm hj hc' he
      apply ih _ _ hV hn
      · exact fun p z hz => (hf p _ (hm hz)).comp z (hc z hz)
      have := loses_at_most_one (fderiv ℝ (F past) x)
      omega
    push Not at h
    obtain ⟨x,hx⟩ := hu
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    have hv : DifferentiableOn ℝ (F past) (ball x r) :=
      fun z hz => ((hf past z (hb hz)).differentiableAt one_ne_zero).differentiableWithinAt
    obtain ⟨a,ha⟩ := isOpen_ball.exists_is_const_of_fderiv_eq_zero
      (convex_ball x r).isPreconnected hv (fun z hz => h z (hb hz))
    apply extend (j:=id) (V:=ball x r) (fun _ hz => hb hz) (injOn_id _) continuousOn_id ha
    exact ih (a::past) (by omega) isOpen_ball ⟨x,mem_ball_self hr⟩
      (fun p z hz => hf p z (hb hz))

end ThreeBody.MeasurementDimension
