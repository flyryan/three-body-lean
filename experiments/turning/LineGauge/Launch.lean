module

public import LineGauge.Observe

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

open LineRecast LineFold

/-- The pitch can depend on the nonzero amplitude chosen for a direction. -/
def Spans (m X T : List4) : Prop :=
  ∀ d : ℝ, d ≠ 0 → ∃ (p : ℝ) (Z : List4) (s : Data), Trace m X (p • X+d • T) Z s

theorem launch {S : Site} {a p g : ℝ} (h : S.Center) (f : S.From a 1 p g)
    (e : S.raw.P ≠ 0) (l : S.l=1) : Spans S.m S.G.X (LineFold.arm S.b S.t) := by
  intro d u
  have k : S.From (d*a) d (d*p) (d*g) := by
    unfold Site.From at *
    simpa only [one_mul] using f.adjust u
  let A:=S.plane d (d*S.raw.P) u (mul_ne_zero u e)
  let b:=LineAdapt.turn S.raw (d*p) d
  let v:=A.data (d*a) (d*p) ((d*g)^2) 0 1
  have r : Ready S.raw (d*p) d v:=Site.ready h k u e
  obtain ⟨J,P,L,N,w⟩:=Family.data k 1 one_ne_zero
  simp only [one_mul] at w
  have law:=(from_columns (A:=A) w).law
  have q : Axial.transverse A b=(d*p) • S.G.X + d • LineFold.arm S.b S.t := by
    unfold Axial.transverse
    rw [show A.T=d • LineFold.arm S.b S.t from S.axis_one u (mul_ne_zero u e)]
    rfl
  refine ⟨d*p,Axial.normal A b,b.onData v,?_⟩
  rw [← q]
  exact ⟨Axial.board A b (d*a) ((d*g)^2),l,r.entry,rfl,
    Family.scale k,_,r.rotated law⟩

end
end LineGauge
