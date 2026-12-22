import PhaseGraphRates

/-! No nonzero value in the position field gives an invariant velocity graph. -/
namespace Three.PhaseGraph
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z a r p q U V : E}


theorem escape (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p₀ : 0<e) (r₀ : β/α=c e) (f : ∀ a,F (c a)=0)
    (b : PhaseBase.Basis F x y u v D W) (i : I^2= -1) (k : F I=0)
    (s : p∈base F x y) (n : p≠0) :
    p*F (vel I u v)-(PhaseCircle.size u v*up I (D p) (W p)+down I (D p) (W p)*p^2)≠0 := by
  let q:=PhaseCircle.size u v/p
  have a : p*q=PhaseCircle.size u v:=mul_div_cancel₀ _ n
  intro z
  have w : travel D W I p q p=vel I (F u) (F v) := by
    apply mul_left_cancel₀ n
    rw [action,a,←flux m.law k]
    exact (sub_eq_zero.mp z).symm
  obtain ⟨g,h⟩:=rates m.toOrbit b i k n a w
  let A:=base F x y
  have v : q∈A:=A.div_mem (size_mem m.toOrbit) s
  exact PhaseTangent.forbidden m t p₀ r₀ f (rule b I p q)
    (fun _=>kills b _ _ _) (at_x b _ _ _) (at_y b _ _ _) g h
    (A.add_mem s v) (A.mul_mem (constant x y k) (A.sub_mem v s))

end
end Three.PhaseGraph
