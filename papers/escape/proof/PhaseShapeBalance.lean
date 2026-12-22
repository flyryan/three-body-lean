import PhaseShapeRatios

/-! The two homogeneities would force the size to be constant. -/
namespace Three.PhaseShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}


variable (m : Orbit F x y u v d α β γ P Q)
include m

omit [CharZero E] in
theorem balance (h : x*F v=y*F u) :
    x*(α-β*(γ-1)*(x/d)^3)=P-Q*(x/y)^4 := by
  rw [m.first,m.second] at h
  calc
    _ = (P-Q*(x/y)^4) +
        (x*(-β*γ*y/d^3+Q/y^3)-y*(-α/x^2-β*x/d^3+P/x^3))*x^3/y := by
      field_simp [m.nx,m.ny,m.nd]
      ring
    _ = _ := by rw [h,sub_self,zero_mul,zero_div,add_zero]

theorem stationary (t : TurnAway.Axis P Q) (h : area x y u v=0) :
    F x=0 ∧ F y=0 := by
  obtain ⟨f,g,l⟩:=ratios m h
  have i:=balance m l
  have n : P-Q*(x/y)^4≠0 := by
    rcases t with ⟨p,q⟩|⟨p,q⟩
    · rwa [q,zero_mul,sub_zero]
    · rw [p,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero q (pow_ne_zero _ (div_ne_zero m.nx m.ny)))
  have b : α-β*(γ-1)*(x/d)^3≠0 :=
    right_ne_zero_of_mul (i.symm ▸ n)
  let K:=LineFlex.constants m.law
  have u₁ : α-β*(γ-1)*(x/d)^3 ∈ K :=
    K.sub_mem m.ax (K.mul_mem (K.mul_mem m.bx (K.sub_mem m.gx K.one_mem)) (K.pow_mem f _))
  have u₂ : P-Q*(x/y)^4 ∈ K := K.sub_mem m.px (K.mul_mem m.qx (K.pow_mem g _))
  have h₁ : x∈K := by
    rw [(eq_div_iff b).mpr i]
    exact K.div_mem u₂ u₁
  have h₂ : y∈K := by
    have a:=K.div_mem h₁ (show x/y∈K from g)
    rwa [div_div_eq_mul_div,mul_div_cancel_left₀ _ m.nx] at a
  exact ⟨h₁,h₂⟩

end
end Three.PhaseShape
