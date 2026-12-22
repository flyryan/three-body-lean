import EndLoopMiddle

/-! For zero variation both routes agree. With only future shifts the reference route is constant. -/
namespace Three.EndLoop
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse EndGenerator EndJump ImpulseBridge Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z : State}


variable (R : Route m x s)

theorem middle_base (P : Portal m σ (shiftBy m s x)) :
    ∀ᶠ z in 𝓝 ((0,x) : Bundle), middle R P (z.1,0,z.2)=(z.1,0,out R z) := by
  filter_upwards [(out_limit R).eventually (stay P)] with z h
  exact congrArg (fun v : State => (z.1,(0:ℝ),v)) h

theorem base : ∀ᶠ z in 𝓝 ((0,x) : Bundle), loop R (z.1,0,z.2)=z.2 := by
  filter_upwards [middle_base R R.minus,out_back R] with z a b
  rw [loop,a,b]

theorem reference : ∀ᶠ a in 𝓝 ((0,0,x) : Args), control R a = a.2.2 := by
  have c := (visit_limit R).eventually
    (add_law R.plus R.plus R.start R.free.1 (shift_zero m _))
  have e := (EndJump.source_at (0,0,x)).continuousAt.eventually (out_back R)
  filter_upwards [c,e] with a h d
  have t := h (-s-a.2.1)
  simp only [visit,show a.2.1+(-s-a.2.1)= -s by ring] at t
  simp only [control,back,backArg,middle,visit]
  rw [t]
  simp only [back,backArg,sub_zero,sourceAt] at d
  exact d

theorem loop_move : ∀ᶠ a in 𝓝 ((0,0,x) : Args), Reach m a.1 a.2.2 (loop R a) := by
  let g : Args → Args := fun a => (a.1,s,a.2.2)
  have d : AnalyticAt ℝ g (0,0,x) :=
    analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd))
  have f := d.continuousAt.eventually
    (possible R.start R.plus (s:=s) (by norm_num) R.sep rfl)
  have u := (visit_limit R).eventually
    (possible R.minus R.minus (by norm_num) R.free.1 (shift_zero m _))
  have k : Tendsto (backArg s) (𝓝 ((0,0,shiftBy m s x) : Args))
      (𝓝 (0,-s,shiftBy m s x)) := by
    simpa only [backArg,sub_zero] using (arg_at s (0,0,shiftBy m s x)).continuousAt.tendsto
  have v := (k.comp (middle_limit R R.minus)).eventually
    (possible R.plus R.start (by norm_num) R.free.1 (reverse m x s))
  filter_upwards [f,u,v] with a b i j
  have h : Reach m a.1 a.2.2 (out R (sourceAt a)) := b
  have w : Reach m a.1 (out R (sourceAt a)) (middle R R.minus a).2.2 := i
  have t : Reach m a.1 (middle R R.minus a).2.2 (loop R a) := j
  exact (h.trans w).trans t

end
end Three.EndLoop
