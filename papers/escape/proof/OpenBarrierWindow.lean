import OpenEquationFinal

/-! Near an open isosceles diagram only the designated equality can occur. -/
namespace Three.OpenBarrier
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple}


structure Window (v : Point) : Prop where
  area : pole v ≠ 0
  first : speed v .x ≠ speed v .z
  second : speed v .y ≠ speed v .z

theorem Window.apart (w : Window v) : Apart v :=
  fun e => (length_pos_iff _).mpr (ImpulseGeometry.velocity_edges w.area e)

theorem Window.near (w : Window v) : ∀ᶠ a in 𝓝 v, Window a := by
  have c : ContinuousAt pole v := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [pole,cross,at_x,at_y] <;> fun_prop
  have h (i) := (ExitVariation.length_cont i).continuousAt (x:=v)
  filter_upwards [c.eventually_ne w.area,((h .x).ne_iff_eventually_ne (h .z)).mp w.first,
    ((h .y).ne_iff_eventually_ne (h .z)).mp w.second] with a f l k
  exact ⟨f,l,k⟩

theorem Window.only (w : Window v) (e : ¬Scalene v) : balance v = 0 := by
  by_contra a
  have y : speed v .x ≠ speed v .y := sub_ne_zero.mp a
  apply e
  refine ⟨w.area,?_⟩
  intro i j f
  cases i <;> cases j <;> first | exact (f rfl).elim | exact y | exact y.symm | exact w.first | exact w.first.symm | exact w.second | exact w.second.symm

end
end Three.OpenBarrier
