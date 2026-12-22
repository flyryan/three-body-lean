import ExitDecaySum

/-! Fix the integration constant using the limiting velocity. -/
namespace Three.ExitDecay
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma constant_tail (f : ℝ → Point) (d : ∀ᶠ s in atTop, HasDerivAt f 0 s)
    (l : Tendsto f atTop (𝓝 0)) : ∀ᶠ s in atTop, f s=0 := by
  obtain ⟨a,ha⟩:= eventually_atTop.1 d
  have e : ∀ᶠ s in atTop, f s=f a := by
    filter_upwards [eventually_ge_atTop a] with s h
    apply constant_of_has_deriv_right_zero (a:=a) (b:=s) (f:=f) _ _ s ⟨h,le_rfl⟩
    · exact fun u hu => (ha u hu.1).continuousAt.continuousWithinAt
    · exact fun u hu => (ha u hu.1).hasDerivWithinAt
  have z : f a = 0 := tendsto_nhds_unique ((tendsto_const_nhds (x:=f a)).congr' (e.mono fun _ a=>a.symm)) l
  rwa [z] at e

theorem exit (p : Scalene v) (d : δ≠0) {G D : ℝ→Point}
    (o : ExitVariation.ODE m g v (offset m v δ) G D)
    (l : Tendsto D atTop (𝓝 0)) :
    ∀ᶠ s in atTop, D s=ExitImpulse.U m v g (ExitLine.line s v (offset m v δ)) := by
  let U₀ := fun s=>ExitImpulse.U m v g (ExitLine.line s v (offset m v δ))
  have h : ∀ᶠ s in atTop, HasDerivAt (fun z=>D z-U₀ z) 0 s := by
    filter_upwards [o] with s a
    have b : HasDerivAt (fun z=>ExitLine.line z v (offset m v δ)) v s := by
      simpa [ExitLine.line] using ((hasDerivAt_id' s).smul_const v).add_const (offset m v δ)
    have r:=a.2.sub (ExitImpulse.derivative p b (regular_line p m d s) m g)
    rw [ExitDirection.force p,sub_self] at r
    exact r
  have k:=l.sub (disappears p m (offset m v δ) g)
  rw [sub_zero] at k
  exact (constant_tail _ h k).mono fun _ a=>sub_eq_zero.mp a

end
end Three.ExitDecay
