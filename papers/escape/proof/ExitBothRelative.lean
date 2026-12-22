import ExitOffsetFinal

/-! Choose a transverse offset at one of the two relative vectors. -/
namespace Three.ExitBoth
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set ExitOffset ExitNormal
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


def StateType (n : V ℝ) (w : Prop) (r : Snapshot) :=
  (w → Frame.inPlane n r) ∧ (¬w → ∀ e : V ℝ, e≠0 → ¬ Frame.inPlane e r)

lemma option (a : pole v≠0) (w : Prop) :
    ∃ b : Point, ExitOffset.normal v b=0 ↔ w := by
  by_cases y : w
  · exact ⟨0,iff_of_true (by rw [ExitOffset.normal,map_zero,sub_zero]) y⟩
  let b : Point:=pack (pole v) 0
  have h : edgeAt b .x = pole v := by funext i;rw [at_x];rfl
  refine ⟨b,iff_of_false (fun e=>?_ ) y⟩
  have t := ((sides a).mp (normal_zero_iff.mp e)).1
  rw [h] at t
  exact (norm_positive a).ne' t

lemma pole_fixed (f : ExitSpeed.flight v z)
    (d : ∀ᶠ t in atTop,lies n (z t)) (k : n≠0) :
    ∀ᶠ t in atTop,lies (pole v) (z t) := by
  have c : Continuous (ExitMirror.turn n) := (ExitMirror.turn n).continuous_of_finiteDimensional
  have a : ExitMirror.turn n v=v := by
    apply tendsto_nhds_unique_of_eventuallyEq (c.continuousAt.tendsto.comp f) f
    filter_upwards [d] with t e
    simp only [Function.comp_apply,map_smul,e.1]
  exact d.mono fun _ e=>⟨ExitNormal.unique k a e.1,ExitNormal.unique k a e.2⟩

end
end Three.ExitBoth
