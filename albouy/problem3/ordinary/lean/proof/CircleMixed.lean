import CircleBrackets

/-! The center and the radius vector vary tangentially in every horizontal tangent direction. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


theorem horizontal_change (n : narrow m g Q) (e : Split m g Q U R H) :
    Moves g Q (bracket Z F ∘ H) := by
  obtain ⟨a,b,k,l,r⟩ := turn v n e
  have i := first v.flow.law v.vertical v.fixed v.tangent e.tangent.1 k v.transported
  have j := next v.vertical v.fixed i (radial_change v e) v.transported
  have u := symmetry (v.vertical.br v.flow) v.vertical v.fixed v.direction
    v.tangent e.tangent.1 k
  rw [r] at j
  have t := (j.sub u).sub (i.scale (2*a))
  apply Moves.cancel (t:=3*b) _ (mul_ne_zero (by norm_num) l)
  convert t using 1
  funext d
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem center_change (n : narrow m g Q) (e : Split m g Q U R H) :
    Moves g Q (bracket Z F ∘ R) := by
  have a : Moves g Q (bracket Z F ∘ U) := by
    rw [v.opposite,←neg_one_smul E]
    exact v.transported.scale _
  rw [e.sum,addV (v.vertical.br v.flow).law] at a
  simpa only [add_sub_cancel_right] using a.sub (horizontal_change v n e)

theorem center_second (n : narrow m g Q) (e : Split m g Q U R H) :
    Moves g Q (bracket Z (bracket Z F) ∘ R) := by
  rw [vec Z _ R,center_fixed v e,zeroV (v.vertical.br v.flow).law,sub_zero]
  exact holds v.vertical v.fixed (center_change v n e)

end
end Three.Circle
