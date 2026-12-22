import IsoPairForces

/-! The variation fixes both lengths and moves a logarithmic rate. -/
namespace Three.IsoPair
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {G m M : ℝ}
  {F W : E → E} {x d a b y : E}


variable (s : Model c G m M F x d a b)
include s

lemma hold (p : c (shape m M)*y^2=width x d)
    (l : Law W) (f : ∀ t,F t=0 → W t=0) (r : W x=0) (q : W y=0) : W d=0 := by
  have m:=congrArg W p
  rw [prodD l,f _ (s.fixed _),powerD l,q,width,l.sub,prodD l,
    LineWall.digit l,powerD l,powerD l,r] at m
  norm_num at m
  exact m.resolve_left s.nd

theorem closed [IsAlgClosed E] (n : a≠b) : LineFlex.Flex F x d a b := by
  obtain ⟨y,t⟩ := IsAlgClosed.exists_pow_nat_eq (width x d/c (shape m M)) zero_lt_two
  have p : c (shape m M)*y^2=width x d := by rw [t,mul_div_cancel₀ _ (shape_ne s)]
  obtain ⟨W,l,f,r,q,u⟩ := IsoFlex.changing (reduced s p) (change s p n)
  refine ⟨W,l,f,r,hold s p l f r q,?_⟩
  by_contra! v
  rw [prodD l,prodD l,v.1,v.2,r,q] at u
  simp at u

end
end Three.IsoPair
