import PoleChartFree
import PoleChartPerturbation
import PoleChartVariation

/-! The outgoing chart satisfies the abstract boundary hypotheses. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


/-- The physical interpretation of the pushed field is proved separately. -/
def field : PoleClock.Field State where
  O := p.O
  op := p.isOpen
  K := K p.κ
  a := p.a
  B := p.B
  ca := fun _ k => (p.rootA.analytic k).continuousAt
  cb := fun _ k => (p.BA k).continuousAt
  ak := fun _ k => (positive k).ne'
  ρ := p.ρ
  an := p.rhoA
  inv := fun _ k => mul_inv_cancel₀ (positive k).ne'
  fixed := fun _ k => fixed k
  rest := fun _ k => stationary_aux k
  j := p.j
  asym := fun _ k => asym k
  effect := fun _ k => (effect k).ne'
  turns := fun _ k => turns k

def flow (w : Space) := p.field.flow w

theorem equations (w : Space) :
    p.flow w = (-(w.1^2)*p.a w,w.2.2.1,
      ((-p.κ / len w.2.1^3) • w.2.1 + w.1^2 • p.tide w, w.1^2 • p.lift w)) := by
  change (-(w.1^2)*p.a w,K p.κ w.2 + w.1^2 • p.B w) = _
  simp only [K,B,Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,add_zero]

end Site

end
end Three.PoleChart
