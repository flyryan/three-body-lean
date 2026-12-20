module

public import ParabolicEscape.Frame

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix
open Tilt
variable {ι:Type} [Fintype ι] [DecidableEq ι] {G:ℝ} {m:ι→ℝ} {I:Set ℝ}

/-- All masses and gravity are supplied. The two bodies numbered
    2 and 3 on the given list need only have equal masses. -/
theorem model (e:Fin 4 ≃ ι) (g:0<G) (p:∀ l,0<m l) (u:m (e 2)=m (e 3)) :
    ∃ (T:ℝ) (q v:ℝ→Four.Row ι ℝ), 0<T ∧
      Four.Physical (fun i=>G*m i) (Ioi T) q v ∧
      (∀t∈Ioi T, ∃n:V ℝ,n≠0 ∧ ∀l k,(q t l-q t k) ⬝ᵥ n=0) ∧
      ¬Four.Plane (Ioi T) q ∧
      Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 (transport e (lift rays))) ∧
      Tendsto v atTop (𝓝 (transport e (lift rays))) ∧
      Tendsto (fun t=>q t (e 2) 2) atTop (𝓝 1) := by
  obtain ⟨T,x,v,r,h,a,b,c,s,t,_⟩:=arrangement
    (mul_pos g (p (e 0))) (mul_pos g (p (e 1))) (mul_pos g (p (e 2)))
  have z : (fun i=>G*m i) ∘ e =
      ![G*m (e 0), G*m (e 1), G*m (e 2), G*m (e 2)] := by
    funext i
    fin_cases i <;> simp [u]
  rw [←z] at h
  refine ⟨T,fun t=>transport e (lift (x t)),fun t=>transport e (lift (v t)),r,
    mapped e _ _ h,?_,still e _ b,transit e _ _ c,?_,?_⟩
  · intro w j
    obtain ⟨n,l,f⟩:=a w j
    exact ⟨n,l,fun _ _=>f _ _⟩
  · exact tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mp s (e.symm i)
  · simpa [lift] using (show Tendsto (fun w=>x w 4) atTop (𝓝 1) from t)

end ParabolicEscape
