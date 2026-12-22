import ExitIsolatedSingle

/-! Separation of all three products away from a repeated square. -/
namespace Three.ExitIsolated
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven ExitIsolate ExitQuartic
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s edge y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}
  {Z : Test K}


structure ThreeEdges (P : Diagram) (l e f : Edge) : Prop where
  le : e≠l
  lf : f≠l
  ef : f≠e
  iso : isolated l P.pos
  heights : ∀ m,P.h m≠0
  w0 : P.wt e f≠0
  w1 : P.wt e l≠0
  w2 : P.wt f l≠0

def vanishes (Z : Test K) (l e f : Edge) :=
  Z.Z e f=0 ∧ Z.Z e l=0 ∧ Z.Z f l=0

lemma other (t : ThreeEdges P l e f) (d : different P e f) :
    ExitSheet.separate e P.pos P.heights := by
  intro edge m
  by_cases y : edge=l
  · exact Or.inl (by rw [y];exact (t.iso e t.le).symm)
  have z : edge=f := by
    have u:=t.le
    have v:=t.lf
    have w:=t.ef
    cases edge <;> cases l <;> cases e <;> cases f <;> first | rfl | contradiction
  rw [z]
  exact d

theorem apart (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r P.pos P.heights)
    (t : ThreeEdges P l e f) (d : different P e f) (b : pieces P k i D s r Z l e f) :
    vanishes Z l e f := by
  obtain ⟨u,v⟩:=b.2.2 (other t d)
  exact ⟨detect p q t.heights t.w0 (.inl d) b.1,
    detect p q t.heights t.w1 (.inl (.inl (t.iso e t.le).symm)) u,
    detect p q t.heights t.w2 (.inl (.inl (t.iso f t.lf).symm)) v⟩

end
end Three.ExitIsolated
