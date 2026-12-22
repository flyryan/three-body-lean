import ExitEvenFinal

/-! Transport the two chosen readings together. -/
namespace Three.ExitIsolate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}


def blend (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (s : E)
    (X Y : Test ℝ) (A B : K) (l e f : Edge) (r : Edge → E) :=
  i A*run (i.comp k) s r P.pos (P.read X l e f)+
    i B*run (i.comp k) s r P.pos (P.read Y l e f)

omit [CharZero K] [CharZero E] [IsAlgClosed K] in
lemma carry (P : Diagram) (k : ℝ →+* K) (X Y : Test ℝ) (A B : K)
    (l e f : Edge) (r : Edge → E) (σ : E →+* E) (c : σ.comp i=i) (t : σ s=s) :
    σ (blend P k i s X Y A B l e f r) = blend P k i s X Y A B l e f (σ ∘ r) := by
  have co : σ.comp (i.comp k)=i.comp k := by
    rw [← RingHom.comp_assoc,c]
  have h (a : K) : σ (i a)=i a:=congrArg (fun φ : K →+* E => φ a) c
  simp only [blend,map_add,map_mul,ExitAlphabet.transport,co,t,h]

omit [CharZero K] [IsAlgClosed K] [IsGalois R E] [FiniteDimensional R E] [CharZero E] in
lemma fixes (p : ExitGauge.Frame R i D s) (σ : E ≃ₐ[R] E) :
    σ.toRingHom.comp i=i ∧ σ s=s := by
  obtain ⟨j,m,g⟩:=p.base
  exact ⟨by ext x;exact g.fixed σ ⟨_,m.base x⟩,g.fixed σ ⟨_,m.var⟩⟩

end
end Three.ExitIsolate
