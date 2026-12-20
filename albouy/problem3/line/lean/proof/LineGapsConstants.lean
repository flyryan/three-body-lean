import LineSheetFinal

/-! The full field of first integrals in an algebraically closed differential field is algebraically closed. -/
namespace Three.LineGaps
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {E : Type*} [Field E] [CharZero E] {a b c : ℝ} {k : ℝ →+* E}
  {x y u v J : E} {D : E → E}


theorem closed [IsAlgClosed E] (l : Law D) : IsAlgClosed (LineFlex.constants l) := by
  let K := LineFlex.constants l
  apply IsAlgClosed.of_exists_root
  intro p _ h
  obtain ⟨z,b⟩ := IsAlgClosed.exists_eval₂_eq_zero K.subtype p
    (degree_pos_of_irreducible h).ne'
  have m : AlgebraicOver K.subtype z := ⟨p,h.ne_zero,b⟩
  have u : z∈K := m.fixed l (fun c => c.property)
  refine ⟨⟨z,u⟩,K.subtype.injective ?_⟩
  rw [map_zero,←eval₂_at_apply]
  exact b

end
end Three.LineGaps
