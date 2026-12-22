import ExitExtraRow

/-! Two extra derivatives with zero first inverse-time coefficients. -/
namespace Three.ExitExtra
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitGauge ExitLift ExitFour ExitAlphabet ExitPulse ExitSeries ExitVerify
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b : Edge→ℝ} {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {p : Fin 3 → Expr} {u w : Expr}


def quiet (u : Expr) : Prop := ∀ ε : Edge → ℝ,pulse ε u=0

def append (p : Fin 3 → Expr) (u w : Expr) : Option (Fin 4) → Expr :=
  Three.Radial.cons (p 0) ![p 1,p 2,u,w]

def first (c : Option (Fin 4) → K) : Fin 3 → K :=
  ![c none,c (some 0),c (some 1)]

omit [CharZero K] [IsAlgClosed K] in
lemma cut (r : spans l p) (u₀ : quiet u) (w₀ : quiet w) (c : Option (Fin 4) → K)
    (g : ∀ α β : ℝ,α^2=1 → β^2=1 →
      (∑ e,c e*k (pulse (masks l α β) (append p u w e)))=0) :
    c none=0 ∧ c (some 0)=0 ∧ c (some 1)=0 := by
  have d : ∀ t, first c t=0 := by
    apply r.extend k
    intro α β a b
    simpa [Fintype.sum_option,append,Three.Radial.cons,first,Fin.sum_univ_succ,
      u₀ _,w₀ _] using g α β a b
  exact ⟨d 0,d 1,d 2⟩

end
end Three.ExitExtra
