import OffsetFinal

/-! Diagonal kinetic form for the base and twice the height of the third body over its midpoint. -/
namespace Three.SpinRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.SpinTurn _root_.Three.Stretch
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D Z : E → E} {x y w z o : V E} {Q U a b : Idx → E}
  {R T W : V ℝ} {q v : Point}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma metric (g : ℝ →+* E) (p : twin m t=Jacobi.opposite m (Axial.right t))
    (a b : Idx → E) :
    2*weight m g a b =
      g (Axial.a m t)*(B t a ⋆₃ B t b)+g (Axial.b m t)*(Axial.H t a ⋆₃ Axial.H t b) := by
  cases t <;>
    simp only [Axial.a,Axial.b,twin,apex,Axial.left,Axial.right,Jacobi.opposite,B,
      Axial.H,sides,Oval.weight,dot_add,add_dot,dot_sub,sub_dot,map_add,map_mul,map_ofNat] at p ⊢
    <;> rw [p] <;> ring

lemma zero (g : ℝ →+* E) (p : twin m t=Jacobi.opposite m (Axial.right t))
    (h : ∀ j, axis t j a ⋆₃ axis t j b=0) :
    weight m g a b=0 := by
  have u := metric g p a b
  change 2*weight m g a b=g (Axial.a m t)*(axis t false a ⋆₃ axis t false b)+
    g (Axial.b m t)*(axis t true a ⋆₃ axis t true b) at u
  rw [h,h,mul_zero,mul_zero,add_zero] at u
  exact (mul_eq_zero.mp u).resolve_left two_ne_zero

end
end Three.SpinRates
