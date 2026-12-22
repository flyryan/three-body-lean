import IsoEquationFinal

/-! Conjugation preserves the full scalar differential equation. -/
namespace Three.IsoAlgebra
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineBranch LineAverage LinePolynomial LineChart LineConjugates IsoEquation
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {i : K →+* E} {j : FieldOf K →+* E} {a : ℝ} {k : ℝ →+* K}


omit [CharZero K] [CharZero E] in
theorem mapped {L : Type*} [Field L] {U : L → L}
    (g : E →+* L) (c : ∀ x, g (D x) = U (g x)) (r : E) :
    Sol U (g R) (g b) (g r) ↔ Sol D R b r := by
  unfold Sol
  conv_rhs => rw [←map_eq_zero_iff g g.injective]
  simp only [IsoEquation.polynomial,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,c]

variable {J : Type*} [Field J] [Algebra J E] [FiniteDimensional J E]

omit [CharZero K] in
theorem conjugate (base : Base J j) (m : Param i R j)
    (l : Law D) (d : D R=1) (f : ∀ c, D (i c)=0)
    (s : Sol D R b (i e)) (σ : E ≃ₐ[J] E) :
    Sol D R (σ b) (i e) := by
  have t := (mapped (R:=R) (b:=b) σ.toRingEquiv.toRingHom
    (LineConjugates.commute base m l d f σ) (i e)).mpr s
  change Sol D (σ R) (σ b) (σ (i e)) at t
  rw [base.fixed σ (x:=R) ⟨_,m.var⟩,base.fixed σ (x:=i e) ⟨_,m.base e⟩] at t
  exact t

theorem impossible [IsGalois J E] [IsAlgClosed K]
    (p : 0<a) (base : Base J j) (m : Param i R j)
    (l : Law D) (d : D R=1) (f : ∀ c, D (i c)=0)
    (s : Sol D R b (i (k a))) : False := by
  let _ := Fintype.ofFinite (E ≃ₐ[J] E)
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=E ≃ₐ[J] E)).ne'
  let z : Fin (n+1) ≃ (E ≃ₐ[J] E) := (Fintype.equivFinOfCardEq h).symm
  exact no_average (k:=k) (F:=fun t => z t b) p (LinePlaces.charts m base.finite l d f)
    (fun t => conjugate base m l d f s (z t)) m (moments base z b).1

end
end Three.IsoAlgebra
