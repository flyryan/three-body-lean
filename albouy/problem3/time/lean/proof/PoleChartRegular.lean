import PoleChartReady

/-! Regularity of all scalar terms at the outgoing boundary. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


lemma innerX : Adapted p.O (fun w => w.2.1) :=
  Adapted.base (v:=Prod.fst) (fun z _ => xA z)
lemma innerV : Adapted p.O (fun w => w.2.2.1) :=
  Adapted.base (v:=fun z => z.2.1) (fun z _ => vA z)
lemma ray : Adapted p.O (fun w => p.n w.2) :=
  Adapted.base (v:=p.n) (fun z _ => p.nA z)
lemma turn : Adapted p.O (fun w => p.tangent w.2) :=
  Adapted.base (v:=p.tangent) (fun _ t => tangentA t)
lemma raySq : Ready p.O (fun w => p.N w.2) := p.ray.scalar p.ray
lemma innerE : Ready p.O (fun w => p.e w.2) := Ready.base (u:=p.e) fun _ t => energyA t

theorem legs (b : ℝ) : Adapted p.O (p.leg b) :=
  p.ray.add (Adapted.smul (Ready.par.mul (Ready.const b)) p.innerX)

theorem whole (b : ℝ) : Ready p.O (fun w => len (p.leg b w)) :=
  (p.legs b).norm (fun z k => by rw [p.leg0]; exact k.2.1)

theorem leg_ne (b : ℝ) {z} (k : z ∈ p.O) : len (p.leg b (0,z)) ≠ 0 := by
  rw [leg0];exact (length_pos k.2.1).ne'

theorem binding : Ready p.O p.U :=
  (Ready.const (p.m.G*p.m.m₃)).mul
    (((Ready.const p.m.m₁).div (p.whole p.β) (fun _ k => p.leg_ne p.β k)).add
      ((Ready.const p.m.m₂).div (p.whole (-p.α)) (fun _ k => p.leg_ne (-p.α) k)))

theorem square : Ready p.O p.speedSq :=
  ((((Ready.const 2).mul (((Ready.const p.h).sub p.innerE).add (Ready.par.mul p.binding))).div
      (Ready.const p.ν) (fun _ _ => p.ν_pos.ne')).sub
        ((Ready.par.pow 2).mul (p.turn.scalar p.turn))).div p.raySq (fun _ k => (N_pos k).ne')

theorem rootA : Ready p.O p.a := p.square.sqrt (fun _ t => speedPos t)

theorem outside : Adapted p.O p.Vout :=
  (Adapted.smul p.rootA p.ray).add (Adapted.smul Ready.par p.turn)

theorem rhoA : AnalyticOnNhd ℝ p.ρ p.O :=
  fun z k => (p.rootA.front z k).inv (positive k).ne'

end Site

end
end Three.PoleChart
