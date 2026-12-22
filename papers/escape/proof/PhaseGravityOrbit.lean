import PhaseGravityLaws

/-! Recover the reduced equations from the two vector accelerations. -/
namespace Three.PhaseGravity
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis IsoPair PhaseScale
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {G m M : ℝ} [LinearOrder E] [IsStrictOrderedRing E]


variable (p : Pair c G m M F X Y U V₀ x d)
include p

theorem orbit (t : (2*d)^2=x^2+c (shape m M)*y^2)
    (b : Axis F (k • Y) (k • V₀) y (F y) (IsoPair.across c G m M d)) :
    TurnMotion.Orbit F x y (F x) (F y) (2*d) (c (2*m*G)) (c (8*M*G))
      (c (shape m M)) (spin X U) (spin (k • Y) (k • V₀)) := by
  have a:=p.base
  refine ⟨p.law,p.nx.ne',b.nx,mul_ne_zero two_ne_zero p.nd.ne',
    p.fixed _,p.fixed _,p.fixed _,a.constant,b.constant,t,rfl,rfl,?_,?_⟩
  · rw [a.acceleration,IsoPair.along]
    simp only [map_mul,map_ofNat]
    field_simp [p.nx.ne',p.nd.ne']
    ring
  rw [b.acceleration,IsoPair.across,shape]
  simp only [map_mul,map_ofNat,map_div₀,map_add]
  have n:=(map_ne_zero_iff _ c.injective).mpr p.apex.ne'
  field_simp [p.nd.ne',b.nx]
  ring

end
end Three.PhaseGravity
