import ExitDifferentialFinal

/-! The path derivative may be integrated at a simultaneously moving clock. -/
namespace Three.ExitIncrement
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitDifferential
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


def rate (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  -((2*g) • M (deriv (ExitParameters.track m g v b q h) 0) (clock (s-4)))

lemma difference (f w : Track) (r : J) :
    M (f-w) r=M f r-M w r := by
  funext i
  change TailKernel.moment (f i-w i) r=
    TailKernel.moment (f i) r-TailKernel.moment (w i) r
  rw [←evalM_eq,←evalM_eq,←evalM_eq,map_sub]

lemma equation (e : 1<s) :
    t⁻¹ • (W m g v b q h t s-W m g v b q h 0 s) =
      -((2*g) • M (t⁻¹ • (ExitParameters.track m g v b q h t -
        ExitParameters.track m g v b q h 0)) (clock (s-4))) := by
  have w := difference (ExitParameters.track m g v b q h t)
    (ExitParameters.track m g v b q h 0) (spot (s-4))
  rw [spot_value (by linarith : -3<s-4)] at w
  rw [M_smul,w,smul_comm (2*g)]
  simp only [W,ExitFlight.rate,TailFlight.vel,ExitParameters.track,smul_sub]
  abel

lemma joint (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun z : ℝ × ℝ => z.1⁻¹ •
      (W m g v b q h z.1 z.2 - W m g v b q h 0 z.2))
      (around s) (𝓝 (rate m g v b q h s)) := by
  have a := (ExitParameters.analytic c g b).differentiableAt.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add] at a
  have d := ExitMoment.second_time (a.comp (tendsto_fst (g:=𝓝 s))) tendsto_snd e
  have j : ∀ᶠ z in around s, 1<z.2 := tendsto_snd.eventually (lt_mem_nhds e)
  apply (d.const_smul (2*g)).neg.congr'
  filter_upwards [j] with z hz
  exact (equation hz).symm

end
end Three.ExitIncrement
