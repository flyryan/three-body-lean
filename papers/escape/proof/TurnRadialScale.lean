import TurnRadialSize

/-! Recover a dilation of both positions along the reduced time equations. -/
namespace Three.TurnRadial
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape 
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}


theorem dilation (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0) :
    ∃ W, Law W ∧ (∀ a,F a=0 → W a=0) ∧ W x=x ∧ W y=y := by
  let D:=clock F x (y/x) (area x y u v) (d/x) γ
  have k (z) (q : F z=0) : D z=0:=by simp only [D,clock,q,mul_zero]
  have a : D (P/α)=0:=k _ (by rw [quotient m.law m.a,m.px,m.ax,zero_div,
    mul_zero,zero_div,sub_zero])
  have b : D (γ^2*Q/α)=0:=k _ (by
    rw [quotient m.law m.a,prodD m.law,powerD m.law,m.gx,m.qx,m.ax]
    ring)
  have h : D (energy x y u v d α β P Q/α)=0:=k _ (by
    rw [quotient m.law m.a,conserved m.toOrbit,m.ax,zero_div,mul_zero,zero_div,sub_zero])
  have g:=m.unit
  have z:=equations m
  rw [r] at z g
  obtain ⟨W,l,v₀,z₀,y₀⟩:=vary p g (angular m.a m.g t) (fun a=>k _ (f a))
    (k _ m.gx) a b h z
  have keep (u) (h : F u=0) := v₀ _ (k u h)
  have n : W x≠0:=fun q=>by rw [LineResidue.inv l m.nx,q,neg_zero,zero_mul] at y₀;exact zero_ne_one y₀
  have j:=congrArg W (shape m)
  rw [N,l.sub,powerD l,z₀,l.one,prodD l,keep _ m.gx,powerD l] at j
  have e : W (y/x)=0:=by
    norm_num at j
    simpa [m.g,m.nx,m.ny] using j
  apply IsoPositions.radial_one l keep m.nx n
  have y₁:=prodD l (y/x) x
  rwa [div_mul_cancel₀ _ m.nx,e,zero_mul,zero_add] at y₁

end
end Three.TurnRadial
