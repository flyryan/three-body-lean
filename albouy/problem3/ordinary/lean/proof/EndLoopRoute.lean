import EndJumpFinal

/-! Chart choices at the base and displaced free lines. -/
namespace Three.EndLoop
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse EndGenerator EndJump ImpulseBridge Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z : State}


structure Route (m : Data) (x : State) (s : ℝ) where
  sep : Apart x.2
  free : Clear (shiftBy m s x)
  start : Portal m 1 x
  plus : Portal m 1 (shiftBy m s x)
  minus : Portal m (-1) (shiftBy m s x)

theorem available (g : Eligible m x) (s : ℝ) : Nonempty (Route m x s) := by
  have f := FreeRank.clear g
  have a := FreeRank.shifted g s
  obtain ⟨P⟩ := invert m (σ:=1) (by norm_num) f
  obtain ⟨Q⟩ := invert m (σ:=1) (by norm_num) a
  obtain ⟨R⟩ := invert m (σ:= -1) (by norm_num) a
  exact ⟨⟨f.1,a,P,Q,R⟩⟩

variable (R : Route m x s)

def out (R : Route m x s) (b : Bundle) := jump R.start R.plus (b.1,s,b.2)

def backArg (s : ℝ) (a : Args) : Args := (a.1,-s-a.2.1,a.2.2)

def back (R : Route m x s) (a : Args) := jump R.plus R.start (backArg s a)

theorem reverse (m : Data) (x : State) (s : ℝ) :
    shiftBy m (-s) (shiftBy m s x)=x := by rw [shift_add,add_neg_cancel,shift_zero]

theorem out_zero : out R (0,x) = shiftBy m s x := jump_zero R.start R.plus s

theorem back_zero : back R (0,0,shiftBy m s x)=x := by
  simp only [back,backArg,sub_zero,jump_zero,reverse]

theorem out_at : AnalyticAt ℝ (out R) (0,x) := by
  have d : AnalyticAt ℝ (fun a : Bundle => ((a.1,s,a.2) : Args)) (0,x) :=
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  exact (jump_at R.start R.plus (s:=s) R.sep rfl).comp_of_eq d rfl

theorem arg_at (s : ℝ) (a : Args) : AnalyticAt ℝ (backArg s) a := by
  have d : AnalyticAt ℝ (fun _ : Args => -s) a := analyticAt_const
  exact analyticAt_fst.prod ((d.sub (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem back_at : AnalyticAt ℝ (back R) (0,0,shiftBy m s x) :=
  (jump_at R.plus R.start R.free.1 (reverse m x s)).comp_of_eq
    (arg_at s _) (by simp [backArg])

theorem out_back : ∀ᶠ z in 𝓝 ((0,x) : Bundle), back R (z.1,0,out R z)=z.2 := by
  filter_upwards [EndJump.cancel R.start R.plus (s:=s) R.sep rfl] with z h
  simp only [back,backArg,sub_zero,out]
  exact h

end
end Three.EndLoop
