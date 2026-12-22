import OpenFieldClosed

/-! The scalar obstruction holds over any field admitting the clock derivation. -/
namespace Three.OpenField
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour OpenMasks
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


variable {v : ℝ →+* E}

theorem detects (clock : Clock v D s)
    (q : Roots v s r (dup a) (dup b)) (o : a .x ≠ a .y)
    (u : same (dup a) (dup b) r)
    (eq : D x=run v s (liftR v s r a) a p) (h : OpenEmbed.Rel v s x) :
    vanishes p := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨T,m,w⟩:=extend_rule i.injective (clock.law.post i)
  have d : ∀ z,T (i z)=i (D z):=w
  have ck : Clock (i.comp v) T (i s):=
    ⟨m,by rw [d,clock.step,map_one],by intro a;rw [RingHom.comp_apply,d,clock.real,map_zero]⟩
  obtain ⟨q',u'⟩:=push (i:=RingHom.id E) (k:=v) i (i':=i) rfl rfl rfl q u
  refine closed ck q' o u' ?_ (h.map i)
  rw [d,eq]
  exact passR i rfl rfl rfl a p

end
end Three.OpenField
