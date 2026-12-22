import ExitFourRank

/-! Prescribe the two signs independently after choosing the isolated center. -/
namespace Three.ExitFour
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitAlphabet ExitLift
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b : Edge → ℝ} {r : Edge → E}
  {k : ℝ →+* K} {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr} {R : Type} [Field R] [Algebra R E]
  [FiniteDimensional R E] [IsGalois R E]


omit [CharZero E] in
lemma choose [IsAlgClosed K] (base : Base R j) (m : Param P.i s j)
    (n : s≠0) (t : Full P) (z : Value P s⁻¹ 0)
    (q : Roots (P.i.comp k) s r a b) (o : isolated l a) (u : same a b r)
    {g h : ℝ} (v : g^2=1) (w : h^2=1) :
    ∃ σ : E ≃ₐ[R] E, ∀ e,Value P (σ (r e)/s) (k (masks l g h e)) := by
  obtain ⟨e,f,d,c,all⟩:=two l
  obtain ⟨σ,h₁,h₂,h₃⟩:=ExitBranch.real base m n t z k
    (q.square l) (q.square e) (q.square f) (q.height _) (q.height _) (q.height _)
    (o _ d) (o _ c) (u f e) (q.live e) (q.live f)
    (show k g^2=1 by rw [←map_pow,v,map_one])
    (show k h^2=1 by rw [←map_pow,w,map_one])
  refine ⟨σ,?_⟩
  intro i
  rcases all i with rfl|rfl|rfl
  · simpa [masks] using h₁
  · simpa [masks,d] using h₂
  · simpa [masks,c] using h₃

end
end Three.ExitFour
