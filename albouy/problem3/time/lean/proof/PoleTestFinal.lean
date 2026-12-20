import PoleTestRate

/-! No rational Newton clock on a prescribed physical joint level. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse


open RealPhase

theorem impossible (p : Site) {f g : Phase}
    (v : g ∉ equationsOf (p.m.shell p.h p.L))
    (h : step p.m f g ∈ equationsOf (p.m.shell p.h p.L)) : False := by
  obtain ⟨d,F,G,a,b,u⟩ := p.divide f g
  have y := visible (p:=p) (d:=d) b (fun z k => (u z k).2) v
  apply PoleClock.Field.impossible (A:=p.field) (T:=fun w => F w/G w) a b y
  intro z k
  filter_upwards [near (p:=p) k,(a.analytic k).eventually_analyticAt,
    (b.analytic k).eventually_analyticAt] with w c s r i j
  have e : DifferentiableAt ℝ (fun x => F x/G x) w :=
    (s.div r j).differentiableAt
  exact ⟨(mul_div_cancel₀ _ j).symm,e,(c i).change u e j h⟩

/-- At any given real energy and angular momentum, no rational function on phase
space has Newton derivative equal to one modulo the joint shell. -/
theorem no_clock (m : Data) (h : ℝ) (L : V ℝ) {f g : Phase}
    (v : g ∉ equationsOf (m.shell h L)) :
    g*m.derivative f - f*m.derivative g - g^2 ∉ equationsOf (m.shell h L) :=
  fun e => impossible ⟨m,h,L⟩ (f:=f) (g:=g) v e

end
end Three.PoleChart.Site
