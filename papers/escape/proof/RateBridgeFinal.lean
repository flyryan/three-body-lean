import RateBridgeSingle

/-! Transfer of the scalar obstruction to Cartesian prime ideals. -/
namespace Three.RateBridge
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre ZPlane
variable {E : Type} [Field E] [CharZero E] {φ : Phase →+* E} {Z F : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {i j : Idx}


theorem exclude (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    {P : Body E} {B : Subfield E} (s : AngularGap.Planar P B F) (M : Parametric P B)
    (base : ∀ Z, Law Z → (Fibre.Fixes φ Z ↔ AngularGap.Holds P B Z))
    (rates : ∀ Z, Law Z → Fibre.Fixes φ Z →
      ((∀ i, Z (φ (velocity i))=0) ↔ AngularGap.Still P F Z)) :
    (cartEquations S).height≠(positionEquations S).height+5 := by
  intro t
  obtain ⟨⟨Z,z,g,a⟩,i,b⟩ := middle w p t
  apply a
  apply (rates Z z g).mpr
  refine AngularGap.single s M (φ (velocity i)) ?_ Z z ((base _ z).mp g)
  intro Y y k e
  have l := (base _ y).mpr k
  exact (rates _ y l).mp (b _ y l e)

end
end Three.RateBridge
