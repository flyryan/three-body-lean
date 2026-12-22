import TurnBaseCarry

/-! All the reduced equations extend along any differential embedding. -/
namespace Three.TurnBase
noncomputable section
open TurnMotion LineField ZPlane LogPole LinePole IsoConic IsoRatio Polynomial
variable {E L : Type*} [Field E] [Field L] {F W : E → E} {D V : L → L}
  {i : E →+* L} {x y u v d α β γ P Q : E} {z : L} {p : E[X]}


theorem push (m : Orbit F x y u v d α β γ P Q)
    (g : E →+* L) (l : Law D) (h : ∀ z,D (g z)=g (F z)) :
    Orbit D (g x) (g y) (g u) (g v) (g d) (g α) (g β) (g γ) (g P) (g Q) := by
  refine ⟨l,(map_ne_zero g).mpr m.nx,(map_ne_zero g).mpr m.ny,(map_ne_zero g).mpr m.nd,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h,m.ax,map_zero]
  · rw [h,m.bx,map_zero]
  · rw [h,m.gx,map_zero]
  · rw [h,m.px,map_zero]
  · rw [h,m.qx,map_zero]
  · rw [←map_pow,m.dist,map_add,map_pow,map_mul,map_pow]
  · rw [h,m.left]
  · rw [h,m.right]
  · rw [h,m.first,map_add,map_sub,map_div₀,map_pow,map_neg,map_div₀,map_mul,map_pow,map_div₀,
      map_pow]
  rw [h,m.second,map_add,map_div₀,map_pow,map_div₀,map_pow,map_mul,map_mul,map_neg]

end
end Three.TurnBase
