import SpacePlaceCoefficients

/-! A transcendental radial rate permits specialization simultaneously with the side. -/
namespace Three.SpacePlace
noncomputable section
open Three RatioLocal Polynomial LineChart LinePolynomial ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E}


lemma Origin.charZero [CharZero E] (o : Origin G V) : CharZero (Base V) := by
  have g (n : ℕ) : D (n:E)=0 := by
    induction n with
    | zero => rw [Nat.cast_zero,G.law.zero]
    | succ n h => rw [Nat.cast_succ,G.law.add,h,G.law.one,add_zero]
  constructor
  intro m n e
  have c:=(Read.nat V m).sub (Read.nat V n)
  rw [e,sub_self,Read.small,ValuationSubring.mem_nonunits_iff_or] at c
  have k : D ((m:E)-(n:E))=0:=by rw [G.law.sub,g,g,sub_zero]
  exact Nat.cast_injective (R:=E)
    (sub_eq_zero.mp (c.resolve_right (fun j=>j (o.base _ (Umbilic.killInv G.law k)))))

theorem specialize (G : Clock D s) {j : FieldOf (LineFlex.constants G.law) →+* E}
    (m : Param (LineFlex.constants G.law).subtype s j) (h : ¬AlgebraicOver j r) :
    ∃ V : ValuationSubring E, Origin G V ∧ Read V r 0 := by
  obtain ⟨V,b,u,v⟩:=pair_zero m h
  exact ⟨V,⟨fun a d=>b ⟨a,d⟩,(Read.small V).mpr u⟩,(Read.small V).mpr v⟩

end
end Three.SpacePlace
