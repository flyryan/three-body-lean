import ExitEventuallyRead

/-! Return from the shifted chart to the original time coordinate. -/
namespace Three.ExitEventually
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitMotion ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase} {p u : ℝ → Triple}


lemma late (c : m.Motion I z) (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart v) (l : ExitSpeed.flight v z) (P : Phase) :
    (∀ᶠ t in atTop,RealPhase.observe (z t) P=0) ∨
    (∀ᶠ t in atTop,RealPhase.observe (z t) P≠0) := by
  obtain ⟨s,y,jy,e⟩ := (ExitMotion.join c j h l).exists
  have a : ∀ᶠ t in atTop,Apart (y t).1 := by
    have w : Tendsto (fun t:ℝ=>t+s) atTop atTop :=
      tendsto_atTop_add_const_right atTop s tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ),w.eventually j] with t p i
    rw [←e t p]
    exact c.ok _ i
  have move : Tendsto (fun t:ℝ=>t-s) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using
      tendsto_atTop_add_const_right atTop (-s) (show Tendsto (fun t : ℝ=>t) atTop atTop from tendsto_id)
  have ab : ∀ᶠ t in atTop, z t=y (t-s) := by
    filter_upwards [eventually_ge_atTop s] with t p
    simpa only [sub_add_cancel] using e (t-s) (sub_nonneg.mpr p)
  rcases ExitRare.dichotomy (paired jy a P) with r|r
  · left
    filter_upwards [ab,move.eventually r] with t b k
    rwa [b]
  · right
    filter_upwards [ab,move.eventually r] with t b k
    rwa [b]

end
end Three.ExitEventually
