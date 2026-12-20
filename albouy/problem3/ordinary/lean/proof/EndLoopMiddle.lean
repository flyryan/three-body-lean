import EndLoopRoute

/-! Three moves in the same physical units, changing the chosen end only on the middle leg. -/
namespace Three.EndLoop
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse EndGenerator EndJump ImpulseBridge Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z : State}


def visit (R : Route m x s) (a : Args) : Args := (a.1,a.2.1,out R (sourceAt a))

def middle (R : Route m x s) (P : Portal m σ (shiftBy m s x)) (a : Args) : Args :=
  (a.1,a.2.1,jump P P (visit R a))

def loop (R : Route m x s) (a : Args) := back R (middle R R.minus a)

def control (R : Route m x s) (a : Args) := back R (middle R R.plus a)

variable (R : Route m x s)

theorem visit_at : AnalyticAt ℝ (visit R) (0,0,x) := by
  have a := (out_at R).comp_of_eq (EndJump.source_at (0,0,x)) rfl
  exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod a)

theorem visit_zero : visit R (0,0,x)=(0,0,shiftBy m s x) := by
  simp only [visit,sourceAt,out_zero]

theorem middle_at (P : Portal m σ (shiftBy m s x)) :
    AnalyticAt ℝ (middle R P) (0,0,x) := by
  have a := (jump_at P P R.free.1 (shift_zero m _)).comp_of_eq (visit_at R) (visit_zero R)
  exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod a)

theorem middle_zero (P : Portal m σ (shiftBy m s x)) :
    middle R P (0,0,x)=(0,0,shiftBy m s x) := by
  simp only [middle,visit_zero,jump_zero,shift_zero]

theorem loop_at : AnalyticAt ℝ (loop R) (0,0,x) :=
  (back_at R).comp_of_eq (middle_at R R.minus) (middle_zero R R.minus)

theorem loop_zero : loop R (0,0,x)=x := by rw [loop,middle_zero,back_zero]

theorem visit_limit : Tendsto (visit R) (𝓝 ((0,0,x) : Args)) (𝓝 (0,0,shiftBy m s x)) := by
  simpa only [visit_zero] using (visit_at R).continuousAt.tendsto

theorem middle_limit (P : Portal m σ (shiftBy m s x)) :
    Tendsto (middle R P) (𝓝 ((0,0,x) : Args)) (𝓝 (0,0,shiftBy m s x)) := by
  simpa only [middle_zero] using (middle_at R P).continuousAt.tendsto

theorem out_limit : Tendsto (fun z : Bundle => (z.1,out R z))
    (𝓝 (0,x)) (𝓝 (0,shiftBy m s x)) := by
  have d := (analyticAt_fst.prod (out_at R)).continuousAt.tendsto
  simpa only [out_zero] using d

end
end Three.EndLoop
