import ExitParametersAnalytic

/-! Joint limits of both corrections when time and coupling vary. -/
namespace Three.ExitParameters
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


lemma velocity (c : TailChart.Branch m v q h) (g : ℝ) (b : Point)
    (a : Tendsto t₀ l (𝓝 0)) (d : Tendsto u l (𝓝 s)) (e : 1<s) :
    Tendsto (fun i=>W m g v b q h (t₀ i) (u i)) l (𝓝 (W m g v b q h 0 s)) := by
  have w:= ExitMoment.second_time ((analytic c g b).continuousAt.tendsto.comp a) d e
  have k:=ExitMoment.clock_limit d e
  have j:=(tendsto_const_nhds (x:=g)).mul (k.pow 2)
  have y:=(tendsto_const_nhds (x:=v)).sub (j.smul (tendsto_const_nhds (x:=PathForce.A m v)))
  exact (y.sub ((tendsto_const_nhds (x:=2*g)).smul w)).sub_const v

lemma shift (c : TailChart.Branch m v q h) (g : ℝ) (b : Point)
    (a : Tendsto t₀ l (𝓝 0)) (d : Tendsto u l (𝓝 s)) (e : 1<s) :
    Tendsto (fun i=>Z m g v b q h (t₀ i) (u i)) l (𝓝 (Z m g v b q h 0 s)) := by
  have m₀:=(analytic c g b).continuousAt.tendsto.comp a
  have y:=ExitMoment.first_time m₀ d e
  have w:=ExitMoment.second_time m₀ d e
  have k:= (ExitMoment.clock_limit d e).log (clock_pos (T:=s-4) (by linarith)).ne'
  have d₀:=(d.sub_const 4).add_const 4
  have z:= (d₀.smul (tendsto_const_nhds (x:=v))).add_const b
  have r:=(tendsto_const_nhds (x:=g)).mul (k.const_mul 2)
  have j:=z.add (r.smul (tendsto_const_nhds (x:=PathForce.A m v)))
  exact (j.add ((tendsto_const_nhds (x:=2*g)).smul (y.sub (d₀.smul w)))).sub
    (d.smul (tendsto_const_nhds (x:=v)))

lemma position (c : TailChart.Branch m v q h) (g : ℝ) (b : Point)
    (a : Tendsto t₀ l (𝓝 0)) (d : Tendsto u l (𝓝 s)) (e : 1<s) :
    Tendsto (fun i=>X m g v b q h (t₀ i) (u i)) l (𝓝 (X m g v b q h 0 s)) := by
  simp_rw [X_eq]
  exact ((d.smul (tendsto_const_nhds (x:=v))).add_const q).add
    (a.smul (shift c g b a d e))

end
end Three.ExitParameters
