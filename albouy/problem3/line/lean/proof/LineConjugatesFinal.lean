import LineConjugatesSystem

/-! No shape solution can live in any finite Galois extension of the rational shape field. -/
namespace Three.LineConjugates
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K R E : Type*} [Field K] [Field R] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


variable [Algebra R E] [FiniteDimensional R E] [IsGalois R E]

omit [CharZero K] in
theorem produce {a b c : K} (base : Base R j) (m : Param i s j)
    (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i a) (i b) (i c) s)
      (turn (i a) (i b) (i c) s)) :
    ∃ (n : ℕ) (X U F : Fin (n+1) → E), ListEq i D s a b c X U F ∧
      avg F ∈ j.fieldRange ∧ LineSpread.spread F ∈ j.fieldRange := by
  let _ := Fintype.ofFinite (E ≃ₐ[R] E)
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=E ≃ₐ[R] E)).ne'
  let e : Fin (n+1) ≃ (E ≃ₐ[R] E) := (Fintype.equivFinOfCardEq h).symm
  exact ⟨n,fun k => e k x,fun k => e k A,fun k => e k B,
    fun k => conjugate base m l d f r (e k),moments base e B⟩

theorem impossible [IsAlgClosed K] {a b c : ℝ} {k : ℝ →+* K}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (base : Base R j) (m : Param i s j) (l : Law D) (d : D s=1)
    (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i (k a)) (i (k b)) (i (k c)) s)
      (turn (i (k a)) (i (k b)) (i (k c)) s)) : False := by
  obtain ⟨n,X,U,F,r,u,v⟩ := produce base m l d f r
  exact LineTable.impossible ha hb hc (LinePlaces.charts m base.finite l d f) r m u v

end
end Three.LineConjugates
