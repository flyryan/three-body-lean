import RadialRayRadius

/-! Test an algebraic primitive of a reading on any late real interval. -/
namespace Three.RadialRay
noncomputable section
open Filter Topology ExitPulse ExitGerm RadialForm
variable {f r : ℝ → ℝ} {p : Expr} {α γ H A B C : ℝ}

theorem zero (o : α≠γ) (pos : 0<H)
    (q : ∀ᶠ s in atTop,r s ^ 2=(s+α)^2+H)
    (u : ∀ᶠ s in atTop,f s=expression α γ A B C r p s)
    (h : OpenTest.primitive f) : B=0 := by
  obtain ⟨y,d,P,n,w⟩:=h
  obtain ⟨D,clock,c⟩:=ExitGerm.extend
  refine RadialField.detects clock o pos (square q)
    (A:=A) (C:=C) (p:=p) ?_ (OpenEmbed.germ n w)
  rw [c (show ExitGerm.along y f from d),evaluate]
  exact ExitGerm.equals u
end
end Three.RadialRay
