import SpaceLimitOrder

/-! No differential field carries the four rows with the indicated coefficient chart. -/
namespace Three.SpaceLimit
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame LinePole
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


theorem impossible [CharZero F] {G : Clock H s} (q : SpaceRows.Chart G C)
    (m : SpaceRows.System C H r w x) : False :=
  SpaceLift.reduce (SpacePivot.suffice finite) q m

end
end Three.SpaceLimit
