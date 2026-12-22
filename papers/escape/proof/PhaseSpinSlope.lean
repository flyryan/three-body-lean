import PhaseGraphFinal

/-! The angular obstruction applies at every nonzero finite parameter value. -/
namespace Three.PhaseSpin
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle LineChart LinePolynomial Polynomial PhaseField
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z a r p q U V ω : E}


theorem transverse (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p₀ : 0<e) (r₀ : β/α=c e) (f : ∀ a,F (c a)=0)
    (b : PhaseBase.Basis F x y u v D W) (i : I^2= -1) (k : F I=0)
    {j : FieldOf (base F x y) →+* E}
    (h : Param (base F x y).subtype (vel I u v) j) :
    Transverse (base F x y).subtype j (vel I u v) (fun z=>vel I u v*F z) := by
  let A:=base F x y
  intro r n
  obtain ⟨s,w⟩:=PhaseCircle.action b k r.property
  let a : A:=⟨_,flux_mem m.toOrbit k⟩
  let c : A:=⟨_,A.mul_mem (size_mem m.toOrbit) s⟩
  let d : A:=⟨_,w⟩
  refine ⟨X*C a-(C c+C d*X^2),?_,?_⟩
  · dsimp only
    rw [map_sub,map_add,map_mul,map_mul,map_pow,h.X,h.const,h.const,h.const,m.law.sub,
      mul_sub,track b i ((base F x y).subtype r)]
    rfl
  rw [eval_sub,eval_add,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C]
  apply (map_ne_zero A.subtype).mp
  rw [map_sub,map_add,map_mul,map_mul,map_pow]
  exact PhaseGraph.escape m t p₀ r₀ f b i k r.property ((map_ne_zero A.subtype).mpr n)

end
end Three.PhaseSpin
