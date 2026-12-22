import OpenFieldFinite

/-! Use the full constant field in the algebraically closed ambient field. -/
namespace Three.OpenField
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour OpenMasks
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


variable {v : ℝ →+* E}

theorem closed [IsAlgClosed E] (clock : Clock v D s)
    (q : Roots v s r (dup a) (dup b)) (o : a .x ≠ a .y)
    (u : same (dup a) (dup b) r)
    (eq : D x=run v s (liftR v s r a) a p) (h : OpenEmbed.Rel v s x) :
    vanishes p := by
  let K:=LineFlex.constants clock.law
  have : IsAlgClosed K:=LineGaps.closed clock.law
  let j : ℝ →+* K:=v.codRestrict K clock.real
  obtain ⟨_,m⟩:=LinePlaces.variable_map (i:=K.subtype) clock.law clock.step (fun a=>a.property)
  exact field (k:=j) m clock.law clock.step (fun a=>a.property) q o u eq
    (OpenEmbed.algebraic (k:=j) m h)

end
end Three.OpenField
