import ExitMotionContinue

/-! Every separated ordinary exit agrees on a whole ray with a forward chart solution. -/
namespace Three.ExitMotion
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d s₀ : ℝ} {J : Set ℝ} {y : ℝ→State}


theorem through (c : m.Motion I z) (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart v) (l : ExitSpeed.flight v z) :
    ∀ᶠ s in atTop,∃ v b g d H,Scales m g d 1 ∧ Sol m g v b H ∧
      ∀ t:ℝ,0≤t→z (t+s)=run m g v b H 1 d 1 t := by
  obtain ⟨R,r⟩:=eventually_atTop.mp j
  filter_upwards [late c j h l,eventually_ge_atTop R] with s a b
  obtain ⟨u,w,g,d,H,r₁,p,q⟩:=a
  have e : (1:ℝ)^2=1:=one_pow _
  refine ⟨u,w,g,d,H,r₁,p,continue_ray c (fun t u=>r _ (by linarith))
    (TailFlight.ordinary p r₁ e) ?_ q.symm⟩
  intro t i
  simpa only [one_mul] using r₁.ray e t i

theorem join (c : m.Motion I z) (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart v) (l : ExitSpeed.flight v z) :
    ∀ᶠ s in atTop, ∃ y : ℝ→State, Join 0 y y ∧ ∀ t:ℝ,0≤t→z (t+s)=y t := by
  filter_upwards [through c j h l] with s a
  obtain ⟨u,w,g,d,H,r,p,q⟩:=a
  refine ⟨run m g u w H 1 d 1,?_,q⟩
  have a : Sol m g u (alter m g u w 0) H:=by simpa only [alter,mul_zero,zero_smul,sub_zero] using p
  have k := joined p a r (show (1:ℝ)^2=1 from one_pow _)
  simpa only [alter,mul_zero,zero_smul,sub_zero,one_mul] using k

end
end Three.ExitMotion
