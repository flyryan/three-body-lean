import ImplicitAnalyticSmall

/-! Construct a local square-root branch in a real commutative Banach algebra. -/
namespace Three.ImplicitAnalytic
noncomputable section
open Filter Topology
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
lemma quadratic (c : A) :
    HasFDerivAt (fun x : A => x + x*(x*c)) (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap 0 := by
  have k : AnalyticAt ℝ (fun x : A => x*c) 0 := analyticAt_id.mul analyticAt_const
  have d := (hasFDerivAt_id (𝕜:=ℝ) (0:A)).smul k.differentiableAt.hasFDerivAt
  have j : (ContinuousLinearMap.id ℝ A).smulRight (0:A)=0 := by ext; simp
  simp only [id_eq,zero_mul,zero_smul,j,zero_add] at d
  have h := (hasFDerivAt_id (𝕜:=ℝ) (0:A)).add d
  rw [add_zero] at h
  exact h

theorem root {a c : A} (u : (a+a)*c=1) :
    ∃ f : A → A, AnalyticAt ℝ f (a*a) ∧ f (a*a)=a ∧
      ∀ᶠ x in 𝓝 (a*a), f x*f x=x := by
  let g : A → A := fun y => y+y*(y*c)
  let w : A → A := fun x => (x-a*a)*c
  have h : AnalyticAt ℝ g 0 := analyticAt_id.add (analyticAt_id.mul
    (analyticAt_id.mul analyticAt_const))
  obtain ⟨b,i,k,l,_⟩ := inverse h _ (quadratic c)
  have e : g 0=w (a*a) := by simp [g,w]
  rw [e] at i k l
  have d : AnalyticAt ℝ w (a*a) := (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  refine ⟨fun x => a+b (w x),analyticAt_const.add (i.comp (f:=w) d),by simp only [k,add_zero],?_⟩
  filter_upwards [d.continuousAt.eventually l] with x t
  let y := b (w x)
  have r : y+y*(y*c)=(x-a*a)*c := t
  change (a+y)*(a+y)=x
  linear_combination (a+a)*r - (y*y-x+a*a)*u

end
end Three.ImplicitAnalytic
