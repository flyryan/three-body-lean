module

public import ParabolicEscape.Forces
public import ParabolicEscape.Moving

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix
open Tilt
variable {v:ℝ→Chart}

/-- A genuine future interval on which all four equations hold. -/
theorem arrangement (p:0<a) (q:0<b) (r:0<c) :
    ∃ (T : ℝ) (X V:ℝ→Chart), 0<T ∧
      Four.Physical ![a,b,c,c] (Ioi T) (fun t=>lift (X t)) (fun t=>lift (V t)) ∧
      (∀t∈Ioi T,∃ n:Tilt.V ℝ,n≠0 ∧ ∀l k,(lift (X t) l-lift (X t) k) ⬝ᵥ n=0) ∧
      ¬Four.Plane (Ioi T) (fun t=>lift (X t)) ∧
      Tendsto (fun t=>t⁻¹ • lift (X t)) atTop (𝓝 (lift rays)) ∧
      Tendsto (fun t=>lift (V t)) atTop (𝓝 (lift rays)) ∧
      Tendsto (fun t=>X t 4) atTop (𝓝 1) ∧
      Tendsto (fun t=>age t^4*X t 0) atTop (𝓝 (coefficient a b)) := by
  obtain ⟨x,v,H⟩:=ascent p q c
  have u:=H.height.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have g:=((eventually_gt_atTop (0:ℝ)).and (H.rising.and (u.and (H.speed.and H.accel))))
  obtain ⟨T,P⟩:=eventually_atTop.1 g
  have i (t:ℝ) (j:t∈Ioi T) : 0<x t 0 := (P t (le_of_lt j)).2.1
  have k (t:ℝ) (j:t∈Ioi T) : 0<x t 4 := (P t (le_of_lt j)).2.2.1
  refine ⟨T,x,v,(P T le_rfl).1,?_,fun t j=>flat (k t j),
    seen H.linear (eventually_gt_atTop _) i k,?_,
    lift_cont.continuousAt.tendsto.comp H.slope,H.height,H.pair⟩
  · refine ⟨?_,isOpen_Ioi,isPreconnected_Ioi,fun t j=>apart (i t j) (k t j),
      fun t j=>lift_deriv (P t (le_of_lt j)).2.2.2.1,?_⟩
    · intro l
      fin_cases l <;> simp <;> assumption
    · intro t j
      rw [lift_force (i t j)]
      exact lift_deriv (P t (le_of_lt j)).2.2.2.2
  · exact (lift_cont.continuousAt.tendsto.comp H.linear).congr'
      (Eventually.of_forall fun t=>lift_smul _ _)

end ParabolicEscape
