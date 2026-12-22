import IsoPairHeight

/-! The full-width mass normalization and the pair of Newton forces. -/
namespace Three.IsoPair
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {G m M : ℝ}
  {F W : E → E} {x d a b y : E}


variable (s : Model c G m M F x d a b)
include s

theorem wide :
    x^2*F (a*x)=c (2*m*G)*radial (c (ratio m M)) (2*d/x) := by
  rw [prodD s.law,s.left,s.base,along,radial,ratio]
  simp only [map_mul,map_ofNat,map_div₀]
  have m₀ := (map_ne_zero_iff _ c.injective).mpr s.twin.ne'
  field_simp [s.nx,s.nd]
  ring

theorem tall (p : c (shape m M)*y^2=width x d) :
    x^2*F (b*y) = -c (2*m*G)*c (ratio m M)*c (shape m M)*(y/x)/(2*d/x)^3 := by
  rw [prodD s.law,s.right,altitude s p,across,ratio,shape]
  simp only [map_mul,map_ofNat,map_div₀,map_add]
  have m₀ := (map_ne_zero_iff _ c.injective).mpr s.twin.ne'
  have n₀ := (map_ne_zero_iff _ c.injective).mpr s.apex.ne'
  field_simp [s.nx,s.nd]
  ring

theorem reduced (p : c (shape m M)*y^2=width x d) :
    Motion c (ratio m M) F x y (a*x) (b*y) (2*d/x) (c (2*m*G)) (c (shape m M)) :=
  ⟨s.law,s.fixed,div_pos (mul_pos (by norm_num) s.apex) s.twin,units s,
   s.fixed _,s.fixed _,(map_ne_zero_iff _ c.injective).mpr
     (mul_pos (mul_pos zero_lt_two s.twin) s.gravity).ne',shape_ne s,s.nx,
   div_ne_zero (mul_ne_zero (by norm_num) s.nd) s.nx,form s p,
   s.base,altitude s p,wide s,tall s p⟩

end
end Three.IsoPair
