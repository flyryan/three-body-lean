import EndLoopReturn

/-! A physical perturbation with its first nonzero variation, jointly analytic at zero coupling. -/
namespace Three.EndLoop
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse EndGenerator EndJump ImpulseBridge Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z : State}


variable (R : Route m x s)

theorem returned_zero : returned R 0=0 := by
  change fderiv ℝ (back R) (anchor R 0) (direction R 0)=0
  rw [direction_zero,map_zero]

theorem returned_rate : HasDerivAt (returned R) (FreeImpulse.column m s x) 0 := by
  have c := (back_at R).fderiv.comp_of_eq (anchor_at R) (anchor_zero R)
  have a := c.differentiableAt.hasDerivAt.clm_apply (direction_rate R)
  rw [direction_zero,map_zero,zero_add] at a
  simp only [Function.comp_apply,anchor_zero,back_action] at a
  exact a

structure Variation (m : Data) (x v : State) where
  path : Args → State
  derivative : ℝ → State
  analytic : AnalyticAt ℝ path (0,0,x)
  fixes : ∀ᶠ z in 𝓝 ((0,x) : Bundle), path (z.1,0,z.2)=z.2
  physical : ∀ᶠ a in 𝓝 ((0,0,x) : Args), Reach m a.1 a.2.2 (path a)
  change : ∀ᶠ k in 𝓝 (0:ℝ), HasDerivAt (fun b => path (k,b,x)) (derivative k) 0
  initial_zero : derivative 0=0
  first_order : HasDerivAt derivative v 0

theorem actual (g : Eligible m x) (s : ℝ) :
    Nonempty (Variation m x (FreeImpulse.column m s x)) := by
  obtain ⟨a⟩ := available g s
  exact ⟨⟨loop a,returned a,loop_at a,base a,loop_move a,loop_rate a,
    returned_zero a,returned_rate a⟩⟩

end
end Three.EndLoop
