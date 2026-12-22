import ExitGaugeFinal

/-! Changing just the sign of a distinguished radical. -/
namespace Three.ExitSheet
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitGauge ExitLift ExitFour ExitAlphabet ExitPulse
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b : Edge→ℝ} {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]


def separate (l : Edge) (a b : Edge → ℝ) : Prop :=
  ∀ e,e≠l → a l≠a e ∨ b l≠b e

def flip (l : Edge) (r : Edge → E) (e : Edge) := if e=l then -r e else r e

omit [CharZero E] in
theorem single (base : Base R j) (m : Param i s j)
    (q : Roots (i.comp k) s r a b) (d : separate l a b) :
    ∃ σ : E ≃ₐ[R] E, σ ∘ r=flip l r := by
  obtain ⟨e,f,t,y,all⟩:=two l
  obtain ⟨σ,u,v,w⟩ := ExitSigns.independent base m
    (ExitSigns.isolate k (q.height l) (d e t) (d f y))
    (q.square l) (q.square e) (q.square f) (q.live e) (q.live f)
  refine ⟨σ,?_⟩
  funext j₀
  rcases all j₀ with rfl|rfl|rfl
  · simpa [flip] using u
  · simpa [flip,t] using v
  · simpa [flip,y] using w

end
end Three.ExitSheet
