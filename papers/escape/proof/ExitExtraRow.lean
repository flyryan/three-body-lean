import ExitVerifyFinal

/-! The coefficient of inverse time must vanish on the four signed branches. -/
namespace Three.ExitExtra
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitGauge ExitLift ExitFour ExitAlphabet ExitPulse ExitSeries ExitVerify
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b : Edge→ℝ} {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {p : Fin 3 → Expr} {u w : Expr}


theorem pulse_zero {ι : Type} [Fintype ι] (p : ι → Expr)
    (base : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r a b)
    (o : isolated l a) (u : same a b r) (c : ι → K)
    (eq : made D (∑ e,i (c e)*run (i.comp k) s r a (p e)))
    {g h : ℝ} (v : g^2=1) (w : h^2=1) :
    (∑ e,c e*k (pulse (masks l g h) (p e)))=0 := by
  obtain ⟨j,m,G⟩:=base.base
  have ch:=LinePlaces.charts m G.finite base.law base.step base.fix
  obtain ⟨P,rfl,z⟩:=ch.back
  obtain ⟨σ,y⟩:=ExitFour.choose G m ch.nonzero z.full z.vanish q o u v w
  let U : E →+* E := σ.toRingHom
  have b₀ : U.comp P.i=P.i := by
    ext x
    exact G.fixed σ ⟨_,m.base x⟩
  have s₀ : U s=s:=G.fixed σ ⟨_,m.var⟩
  have q₁:=(push U b₀ s₀ rfl q u).1
  obtain ⟨x,hx⟩:=eq.move G m base.law base.step base.fix σ
  exact ExitAlphabet.obstruction base.law base.step base.fix ch.nonzero z z.vanish
    q₁.square y (masks_sq l v w) p c (hx.trans (pass U b₀ s₀ rfl p c))

end
end Three.ExitExtra
