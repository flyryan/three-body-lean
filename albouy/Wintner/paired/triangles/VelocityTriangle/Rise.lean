module

public import VelocityTriangle.Apex

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
lemma visible {d w:ℝ} (hw:0<w) {X:ℝ→Chart} {I:Set ℝ} (lim:Tendsto (fun t=>t⁻¹ • X t) atTop (𝓝 (triangle d w)))
    (s:∀ᶠ t in atTop, t∈I) (p:∀ t∈I,0<X t 0) (q:∀ t∈I,0<X t 4) :
    ¬Four.Plane I (fun t=>lift (X t)) := by
  rintro ⟨n,u,r⟩
  obtain ⟨t,w₀⟩:=s.exists
  have a:=r t w₀ 1 0
  simp [lift,dotProduct,Fin.sum_univ_succ] at a
  have m:n 0=0:=a.resolve_left (p t w₀).ne'
  have b (s:ℝ) (e:s∈I) : X s 3*n 1+X s 4*n 2=0 := by
    have l:=r s e 2 0
    simpa [lift,dotProduct,Fin.sum_univ_succ,m] using l
  have z := ((tendsto_pi_nhds.mp lim 3).mul_const (n 1)).add
    ((tendsto_pi_nhds.mp lim 4).mul_const (n 2))
  have l:triangle d w 3*n 1+triangle d w 4*n 2=0 := by
    refine tendsto_nhds_unique z (tendsto_const_nhds.congr' ?_)
    filter_upwards [s] with t ht
    simp only [Pi.smul_apply,smul_eq_mul, mul_assoc,←mul_add,b t ht,mul_zero]
  have g:n 1=0 := by
    simp [triangle,hw.ne'] at l
    exact l
  have h:n 2=0 := by
    have k:=b t w₀
    rw [g,mul_zero,zero_add] at k
    exact (mul_eq_zero.mp k).resolve_left (q t w₀).ne'
  exact u (funext fun i=>by fin_cases i <;> simp [m,g,h])

/-- A genuine future interval on which all four equations hold. -/
theorem rise {d w:ℝ} (p:0<a) (q:0<b) (r:0<c) (hw:0<w) :
    ∃ (T : ℝ) (X V:ℝ→Chart), 0<T ∧
      Four.Physical ![a,b,c,c] (Ioi T) (fun t=>lift (X t)) (fun t=>lift (V t)) ∧
      (∀t∈Ioi T,∃ n:Tilt.V ℝ,n≠0 ∧ ∀l k,(lift (X t) l-lift (X t) k) ⬝ᵥ n=0) ∧
      ¬Four.Plane (Ioi T) (fun t=>lift (X t)) ∧
      Tendsto (fun t=>t⁻¹ • lift (X t)) atTop (𝓝 (lift (triangle d w))) ∧
      Tendsto (fun t=>lift (V t)) atTop (𝓝 (lift (triangle d w))) ∧
      Tendsto (fun t=>X t 4) atTop (𝓝 1) ∧
      Tendsto (fun t=>age t^4*X t 0) atTop (𝓝 (coefficient a b)) := by
  obtain ⟨x,v,H⟩:=half_turn p q c d hw
  have u:=H.height.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have g:=((eventually_gt_atTop (0:ℝ)).and (H.rising.and (u.and (H.speed.and H.accel))))
  obtain ⟨T,P⟩:=eventually_atTop.1 g
  have i (t:ℝ) (j:t∈Ioi T) : 0<x t 0 := (P t (le_of_lt j)).2.1
  have k (t:ℝ) (j:t∈Ioi T) : 0<x t 4 := (P t (le_of_lt j)).2.2.1
  refine ⟨T,x,v,(P T le_rfl).1,?_,fun t j=>flat (k t j),
    visible hw H.linear (eventually_gt_atTop _) i k,?_,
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

end VelocityTriangle
