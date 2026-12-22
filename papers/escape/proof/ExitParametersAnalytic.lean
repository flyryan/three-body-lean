import ExitMomentFinal

/-! The correction series is analytic in the rescaling parameter. -/
namespace Three.ExitParameters
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


def track (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t : ℝ) :=
  TailChart.R m v (ExitFamily.family h g v b q t)

theorem analytic (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    AnalyticAt ℝ (track m g v b q h) 0 := by
  have z := c.analytic.comp_of_eq (ExitFlight.regular g v b q) (at_zero g v b q)
  have l := (solution_near c g b).self_of_nhds
  have a : AnalyticAt ℝ (fun _:ℝ=>v) 0:=analyticAt_const
  exact R_an m a z l.away l.safe

lemma rate_an (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    AnalyticAt ℝ (fun t=>W m g v b q h t s) 0 := by
  have a:=M_at (analytic c g b) (index (T:=s-4) (by linarith))
  have u (z:Point) : AnalyticAt ℝ (fun _:ℝ=>z) 0 := analyticAt_const
  have r : AnalyticAt ℝ (fun _:ℝ=>2*g) 0:=analyticAt_const
  exact ((u _).sub (r.smul a)).sub (u v)

lemma change_an (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    AnalyticAt ℝ (fun t=>Z m g v b q h t s) 0 := by
  have a : -3<s-4:= by linarith
  have u:=P_at (analytic c g b) (index a)
  have w:=M_at (analytic c g b) (index a)
  have c₁ (x : ℝ) : AnalyticAt ℝ (fun _:ℝ=>x) 0:=analyticAt_const
  have c₂ (x : Point) : AnalyticAt ℝ (fun _:ℝ=>x) 0:=analyticAt_const
  have a₁:= u.sub ((c₁ (s-4+4)).smul w)
  exact ((c₂ _).add ((c₁ (2*g)).smul a₁)).sub (c₂ _)

lemma position_an (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    AnalyticAt ℝ (fun t=>X m g v b q h t s) 0 := by
  simp_rw [X_eq]
  exact analyticAt_const.add (analyticAt_id.smul (change_an c g b e))

end
end Three.ExitParameters
