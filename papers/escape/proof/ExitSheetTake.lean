import ExitSheetReverse

/-! Extracting the two parts of a primitive by an involution. -/
namespace Three.ExitSheet
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitGauge ExitLift ExitFour ExitAlphabet ExitPulse
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b : Edge→ℝ} {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]


lemma halves (d : Law D) (p : made D (x+y)) (q : made D (x-y)) :
    made D x ∧ made D y := by
  have n : (2:E)≠0:=by norm_num
  have w : D 2=0 := by rw [show (2:E)=1+1 by norm_num,d.add,d.one,add_zero]
  constructor
  · apply made.cancel d _ w n
    rw [show 2*x=x+y+(x-y) by ring]
    exact p.add d q
  apply made.cancel d _ w n
  rw [show 2*y=x+y-(x-y) by ring]
  exact p.sub d q

omit [CharZero K] [IsAlgClosed K] [IsGalois R E] in
lemma combine (p : ExitGauge.Frame R i D s) (σ : E ≃ₐ[R] E) {F : (Edge → E) → E}
    (pass : ∀ ρ : E ≃ₐ[R] E, ρ (F r) = F (ρ ∘ r))
    (h : made D (F r)) : made D (F r+F (σ ∘ r)) := by
  obtain ⟨j,m,g⟩:=p.base
  rw [←pass]
  exact h.add p.law (h.move g m p.law p.step p.fix σ)

end
end Three.ExitSheet
