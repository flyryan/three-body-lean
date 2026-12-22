import ExitResponseValueRates

/-! The variation of the velocity correction tends to zero in the terminal clock. -/
namespace Three.ExitResponseValue
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


lemma zero (f : Track) : Tendsto (fun s:ℝ=>M f (clock (s-4))) atTop (𝓝 0) := by
  have a := (M_rate f 0).continuousAt.tendsto
  have z : M f 0=0 := funext fun i=>moment_zero (f i)
  rw [←z]
  have e : Tendsto (fun s : ℝ=>s-4) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-4 : ℝ) tendsto_id
  exact a.comp (TailFlight.clock_limit.comp e)

theorem limit (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) :
    Tendsto (ExitIncrement.rate m g v b q h) atTop (𝓝 0) := by
  have d := ((zero (deriv (ExitParameters.track m g v b q h) 0)).const_smul (2*g)).neg
  rw [smul_zero,neg_zero] at d
  exact d

end
end Three.ExitResponseValue
