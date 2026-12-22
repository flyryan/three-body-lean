import PhasePairProject

/-! An independent angular variation for a unit vector over the original field. -/
namespace Three.PhasePair
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z ω a b : E}


theorem turn (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0)
    (w : ω∈base F x y) (n : ω≠0)
    (s : a^2+b^2=1) (j : F a= -ω*b) (h : F b=ω*a) : Rotates F x y u v a b := by
  let g:=algebraMap E (AlgebraicClosure E)
  obtain ⟨Y,l,c₀⟩:=extend_rule g.injective (m.law.post g)
  have k : ∀ z,Y (g z)=g (F z):=c₀
  have o : TurnShape.State Y (g x) (g y) (g u) (g v) (g d) (g α) (g β) (g γ) (g P) (g Q):=by
    refine ⟨TurnBase.push m.toOrbit g l k,(map_ne_zero g).mpr m.a,(map_ne_zero g).mpr m.g,?_,?_⟩
    · simpa only [map_mul,map_div₀,map_sub,map_one,map_ofNat] using congrArg g m.unit
    simpa only [area,map_mul,map_sub] using (map_ne_zero g).mpr m.moving
  apply descend g k
  refine closed (c:=g.comp c) o ((TurnSize.axis_map g).mpr t) p ?_ ?_ (extend g k w)
    ((map_ne_zero g).mpr n) ?_ ?_ ?_
  · rw [RingHom.comp_apply,←map_div₀,r]
  · intro a
    rw [RingHom.comp_apply,k,f,map_zero]
  · rw [←map_pow,←map_pow,←map_add,s,map_one]
  · rw [k,j,map_mul,map_neg]
  rw [k,h,map_mul]

theorem angular (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0)
    (q : F z=0) (n : z≠0) (h₀ : w=x ∨ w=y)
    (s : a^2+b^2=1) (j : F a= -(z/w^2)*b) (h : F b=z/w^2*a) :
    Rotates F x y u v a b := by
  have l : w∈base F x y ∧ w≠0:=by
    rcases h₀ with rfl|rfl
    · exact ⟨PhaseBase.left _ _ _,m.nx⟩
    exact ⟨PhaseBase.right _ _ _,m.ny⟩
  exact turn m t p r f ((base F x y).div_mem (constant x y q)
    ((base F x y).pow_mem l.1 2)) (div_ne_zero n (pow_ne_zero _ l.2)) s j h

end
end Three.PhasePair
