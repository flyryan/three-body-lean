import SpaceMapRow

/-! It suffices to prove impossibility over an algebraically closed field. -/
namespace Three.SpaceMap
noncomputable section
open Three RatioLocal SpaceRows Polynomial ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {ι : E →+* K} {U : K → K} {C : SpaceRows.Row E}


theorem reduction [CharZero E] (q : SpaceRows.Chart G C) (m : SpaceRows.System C D r w x)
    (a : ∀ {S : Type} [Field S] [CharZero S] [IsAlgClosed S]
      {F : S → S} {z y b c : S} {R : SpaceRows.Row S} {g : Clock F z},
      SpaceRows.Chart g R → SpaceRows.System R F y b c → False) : False := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨U,u,k⟩:=extend_rule i.injective (G.law.post i)
  have d (x : E) : i (D x) = U (i x):=(k x).symm
  exact a (chart (image G u d) d q) ((system d).mpr m)

end
end Three.SpaceMap
