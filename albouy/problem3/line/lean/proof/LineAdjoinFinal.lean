import LineAdjoinTransfer

/-! A finite Galois subfield cannot contain all three coordinates of a solution. -/
namespace Three.LineAdjoin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


theorem impossible [IsAlgClosed K] {a b c : ℝ} {k : ℝ →+* K}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (m : Param i s j) (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i (k a)) (i (k b)) (i (k c)) s)
      (turn (i (k a)) (i (k b)) (i (k c)) s))
    (S : IntermediateField j.fieldRange E) [FiniteDimensional j.fieldRange S]
    [IsGalois j.fieldRange S] (u : x∈S) (v : A∈S) (w : B∈S) : False := by
  obtain ⟨U,g,h,o,t⟩ := restrict S m l d f
  apply LineConjugates.impossible (k:=k) (x:=⟨x,u⟩) (A:=⟨A,v⟩) (B:=⟨B,w⟩)
    ha hb hc (base S) (parameter S) g h o
  apply transport (embedding S) t
  simp only [RingHom.comp_apply,constant_eq S m,coordinate_eq S m]
  exact r

end
end Three.LineAdjoin
