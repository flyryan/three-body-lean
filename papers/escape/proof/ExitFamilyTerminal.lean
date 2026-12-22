import ExitDecayFinal

/-! Identify the first velocity correction of the actual free solution. -/
namespace Three.ExitFamily
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}


lemma limit (m : Data) (g : ℝ) (v : Point) (H : Track) :
    Tendsto (ExitFlight.rate m g v H) atTop (𝓝 0) := by
  have z : Tendsto (fun s:ℝ=>s-4) atTop atTop := by
    refine tendsto_atTop.2 fun a=>?_
    filter_upwards [eventually_ge_atTop (a+4)] with s h
    exact le_sub_iff_add_le.mpr h
  have a:= ((TailFlight.speed m g v H).comp z).sub_const v
  rw [sub_self] at a
  exact a

theorem initial (p : Scalene v) (d : δ≠0) (m : Data) (g : ℝ) :
    ∀ᶠ s in atTop, ExitFlight.rate m g v (TailChart.drive m 0 v (offset m v δ)) s =
      ExitImpulse.U m v g (ExitLine.line s v (offset m v δ)) := by
  apply ExitDecay.exit p d (ExitFlight.correction_ode (ExitFlight.solution (safe p m d) m) g 0)
  exact limit _ _ _ _

lemma factor (m : Data) (v : Point) (H : Track) (s t g : ℝ) :
    vel m (g*t) v H (s-4)=v+t • ExitFlight.rate m g v H s := by
  funext i
  simp only [vel,ExitFlight.rate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.ExitFamily
