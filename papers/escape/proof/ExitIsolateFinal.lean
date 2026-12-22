import ExitIsolateParts

/-! Separate the other two terms only if the two remaining squares differ. -/
namespace Three.ExitIsolate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}


def pieces (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (D : E → E)
    (s : E) (r : Edge → E) (Z : Test K) (l e f : Edge) :=
  made D (P.term k i s r Z e f) ∧
  made D (P.term k i s r Z e l+P.term k i s r Z f l) ∧
  (ExitSheet.separate e P.pos P.heights →
    made D (P.term k i s r Z e l) ∧ made D (P.term k i s r Z f l))

theorem project (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r P.pos P.heights)
    (o : isolated l P.pos) (h : same P.pos P.heights r)
    (v : regular P X) (w : regular P Y)
    (le : e≠l) (lf : f≠l) (ef : f≠e)
    (u : made D (blend P k i s X Y A B l e f r)) :
    pieces P k i D s r (join k X Y A B) l e f := by
  have a:=remove p q o h v w u
  have b:=change p q o h v w u l (fun g d=>Or.inl (o g d))
  rw [split_l _ _ _ _ _ _ le lf] at b
  unfold Diagram.pairs at a
  obtain ⟨m,both⟩:=ExitSheet.halves p.law a b
  refine ⟨m,both,fun t=>?_⟩
  have c:=change p q o h v w u e t
  rw [split_e _ _ _ _ _ _ le.symm ef] at c
  have fonly:=(ExitSheet.halves p.law (by
    rw [add_comm,add_assoc];exact a) c).1
  exact ⟨by simpa only [add_sub_cancel_right] using both.sub p.law fonly,fonly⟩

end
end Three.ExitIsolate
