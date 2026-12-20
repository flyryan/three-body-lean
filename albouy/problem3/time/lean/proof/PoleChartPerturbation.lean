import PoleChartTide

/-! Regularity of the rescaled perturbation of the periodic field. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


lemma pull (b : ℝ) : Ready p.O (p.force b) :=
  (Ready.const (p.m.G*p.m.m₃)).div ((p.whole b).pow 3)
    (fun _ k => pow_ne_zero _ (p.leg_ne b k))

theorem tideR : Adapted p.O p.tide :=
  (Adapted.smul (p.pull (-p.α)) (p.legs (-p.α))).sub (Adapted.smul (p.pull p.β) (p.legs p.β))

lemma Nbase : Adapted p.O (fun w => w.2.2.2) :=
  Adapted.base (v:=fun z => z.2.2) (fun z _ => NA z)

lemma twistR : Ready p.O p.twist :=
  ((Ready.const p.μ).mul ((p.pull (-p.α)).sub (p.pull p.β))).mul (p.Nbase.scalar p.innerX)

theorem liftR : Adapted p.O p.lift :=
  (Adapted.smul (((Ready.const p.ν).mul p.raySq).inv
    (fun _ k => (mul_pos p.ν_pos (N_pos k)).ne')) p.ray).add
    (Adapted.smul p.twistR p.Nbase)

theorem BA {z} (k : z ∈ p.O) : AnalyticAt ℝ p.B (0,z) :=
  analyticAt_const.prod ((p.tideR.analytic k).prod (p.liftR.analytic k))

end Site

end
end Three.PoleChart
