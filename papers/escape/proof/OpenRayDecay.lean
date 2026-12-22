import OpenRegularFinal

/-! Identify the zero-coupling correction at every outgoing point, starting from infinity. -/
namespace Three.OpenRay
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse OpenDirection Filter Topology OpenRegular TailKernel TailChart TailFlight
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point} {H : Track} {h : Params → Track} {b : Point}


lemma late (p : Apart v) (q : Point) :
    ∀ᶠ s in atTop, Ahead v (ExitLine.line s v q) := by
  have r (i : Edge) : ∀ᶠ s in atTop, 0 < center v (ExitLine.line s v q) i := by
    filter_upwards [eventually_gt_atTop (-center v q i)] with s h
    rw [OpenDirection.along p]
    linarith
  filter_upwards [r .x,r .y,r .z] with s x y z
  intro i
  cases i <;> assumption

def error (m : Data) (g : ℝ) (v q : Point) (H : Track) (s : ℝ) :=
  ExitFlight.rate m g v H s - U m v g (ExitLine.line s v q)

lemma zero_rate (a : Sol m 0 v q H) (g : ℝ) (k : 1 < s) :
    HasDerivAt (ExitFlight.rate m g v H) (g • PathForce.A m (ExitLine.line s v q)) s := by
  have t := ((ExitFlight.free_rate a g (by linarith : -3 < s-4)).scomp_of_eq s
    ((hasDerivAt_id' s).sub_const 4) rfl).sub_const v
  rw [one_smul,sub_add_cancel] at t
  exact t

lemma rate_difference {f h : ℝ → Point} {z w : Point}
    (a : HasDerivAt f z s) (b : HasDerivAt h w s) (e : w = z) :
    HasDerivAt (fun x => f x - h x) 0 s := by
  subst w
  simpa only [sub_self] using a.fun_sub b

lemma straight (v q : Point) (s : ℝ) :
    HasDerivAt (fun z => ExitLine.line z v q) v s := by
  simpa [ExitLine.line] using ((hasDerivAt_id' s).smul_const v).add_const q

lemma cancel_forward (p : Apart v) (m : Data) (g : ℝ)
    (e : Ahead v (ExitLine.line s v q)) :
    HasDerivAt (fun z => OpenImpulse.U m v g (ExitLine.line z v q))
      (g • PathForce.A m (ExitLine.line s v q)) s := by
  have r := OpenImpulse.derivative (X:=fun z : ℝ => ExitLine.line z v q) (Y:=v) (t:=s)
    p e (straight v q s) m g
  rw [OpenDirection.force p e] at r
  exact r

lemma constant (a : Sol m 0 v q H) (g : ℝ)
    (k : 1 < s) (e : Ahead v (ExitLine.line s v q)) :
    HasDerivAt (fun z => ExitFlight.rate m g v H z -
      OpenImpulse.U m v g (ExitLine.line z v q)) 0 s :=
  rate_difference (zero_rate a g k) (cancel_forward a.away m g e) rfl

set_option maxHeartbeats 720000 in
theorem actual (a : Sol m 0 v q H) (g : ℝ)
    (k : 1 < s) (e : Ahead v (ExitLine.line s v q)) :
    ExitFlight.rate m g v H s = U m v g (ExitLine.line s v q) := by
  have r (u : ℝ) (hu : s ≤ u) : HasDerivAt (error m g v q H) 0 u := by
    unfold error
    refine constant a g (k.trans_le hu) (fun i => ?_)
    have z := e i
    rw [OpenDirection.along a.1] at z ⊢
    linarith
  have l := (ExitFamily.limit m g v H).sub (disappears a.1 m q g)
  rw [sub_zero] at l
  have w := ExitDecay.constant_tail (error m g v q H)
    ((eventually_ge_atTop s).mono r) l
  obtain ⟨u,d,o⟩ := ((eventually_ge_atTop s).and w).exists
  have f := constant_of_has_deriv_right_zero (a:=s) (b:=u) (f:=error m g v q H)
    (fun z hz => (r z hz.1).continuousAt.continuousWithinAt)
    (fun z hz => (r z hz.1).hasDerivWithinAt) u ⟨d,le_rfl⟩
  exact sub_eq_zero.mp (f.symm.trans o)

end
end Three.OpenRay
