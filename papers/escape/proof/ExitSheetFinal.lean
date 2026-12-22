import ExitSheetTake

/-! Two projections used to select the product character. -/
namespace Three.ExitSheet
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitGauge ExitLift ExitFour ExitAlphabet ExitPulse
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b : Edge→ℝ} {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]


theorem even (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r a b)
    (o : isolated l a) (h : same a b r) {F : (Edge → E) → E}
    (pass : ∀ ρ : E ≃ₐ[R] E, ρ (F r) = F (ρ ∘ r)) (u : made D (F r)) :
    made D (F r + F (-r)) := by
  obtain ⟨σ,v⟩:=reverse p q o h
  simpa only [v] using combine p σ pass u

theorem parts (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r a b)
    (o : separate l a b) {F : (Edge → E) → E}
    (pass : ∀ ρ : E ≃ₐ[R] E, ρ (F r) = F (ρ ∘ r))
    (u : made D (F r)) (a₁ : F r=x+y) (a₂ : F (flip l r)=x-y) :
    made D x ∧ made D y := by
  obtain ⟨j,m,g⟩:=p.base
  obtain ⟨σ,v⟩:=single g m q o
  exact halves p.law (a₁ ▸ u) (by
    rw [←a₂,←v,←pass]
    exact u.move g m p.law p.step p.fix σ)

end
end Three.ExitSheet
