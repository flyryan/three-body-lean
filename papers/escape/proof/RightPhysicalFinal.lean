import RightPhysicalForces

/-! Recover the orthogonal-frame equations from actual Newtonian acceleration. -/
namespace Three.RightPhysical
noncomputable section
open Three RatioLocal SpaceRows RatioMotion RatioNewton RightGram
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z α β γ δ θ η σ ρ : E}
  {X Y V₁ V₂ : V E}


/-- The scalar system with its exact force entries. The shape quantities
are the two leg ratio and hypotenuse ratio, measured from the same leg. -/
def System (H : E → E) (t z b d ρ W x J U T : E) :=
  H b=0 ∧ H d=0 ∧ z≠0 ∧ z^2=1+t^2 ∧
  Laws H t ρ W x (left t z b d) (mix t z b) (cross t z d) (right t z d) J U T

omit [CharZero E] in
lemma divide (e : Law H) (v : H x=0) (w : H y=0) (n : y≠0) : H (x/y)=0 := by
  rw [div_eq_mul_inv,prodD e,LineResidue.inv e n,v,w]
  ring

theorem physical (u₀ : Edges D k u v r l w X Y V₁ V₂)
    (h : w^2=r^2+l^2) (m₀ : k+v≠0) (l₀ : l≠0) (i : D (l/r)≠0) :
    ∃ (H : E → E), ∃ ρ W x J U T,System H (l/r) (w/r) (v/(k+v)) (u/(k+v)) ρ W x J U T := by
  have r₀:=u₀.rx
  have t₀:=div_ne_zero l₀ r₀
  let σ:=D (l/r)/(l/r)
  have n:σ≠0:=div_ne_zero i t₀
  let H : E → E:=fun y=>σ⁻¹*D y
  have clk : Clock H (l/r) := by
    refine ⟨u₀.law.scale _,?_,t₀⟩
    change (D (l/r)/(l/r))⁻¹*D (l/r)=l/r
    rw [inv_div,div_mul_cancel₀ _ i]
  have chain (a : E) : D a=σ*H a:=(mul_inv_cancel_left₀ n _).symm
  have cst (a : E) (q : D a=0) : H a=0:=by simp only [H,q,mul_zero]
  obtain ⟨g,m,y⟩:=u₀.constant
  have k₀:=cst (k+v) (by rw [u₀.law.add,g,y,zero_add])
  let ρ:=H r/r
  let W:=SpaceTempo.stretch H r σ
  have o : H r=r*ρ:=(mul_div_cancel₀ _ r₀).symm
  have a' : H σ=σ*(W-2*ρ):=by
    unfold W SpaceTempo.stretch ρ
    rw [add_sub_cancel_left,mul_div_cancel₀ _ n]
  have d : X ⋆₃ Y=0:=by
    have a:=u₀.zz
    rw [sub_dot,dot_sub,dot_sub,u₀.xx,u₀.yy,dot_comm Y X,h] at a
    linear_combination -a/2
  obtain ⟨e₁,e₂,e₃⟩:=metric r₀ u₀.xx u₀.yy d
  have frame : RightGram.Frame H (l/r) ρ W (SpaceTempo.gravity r (l/r) σ (k+v))
      (left (l/r) (w/r) (v/(k+v)) (u/(k+v))) (mix (l/r) (w/r) (v/(k+v)))
      (cross (l/r) (w/r) (u/(k+v))) (right (l/r) (w/r) (u/(k+v)))
      (scaled r X) (scaled r Y) (scaled (r*σ) V₁) (scaled (r*σ) V₂) := by
    refine ⟨clk,div_ne_zero m₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ r₀)
      (pow_ne_zero _ t₀)) (pow_ne_zero _ n)),SpaceTempo.drift clk r₀ n o a' k₀,e₁,e₂,e₃,
      column clk.law chain n r₀ o u₀.dx,column clk.law chain n r₀ o u₀.dy,?_,?_⟩
    · exact velocity clk.law chain n r₀ o a' (u₀.du.trans (force₁ n m₀ r₀ l₀ u₀.wz))
    exact velocity clk.law chain n r₀ o a' (u₀.dp.trans (force₂ n m₀ r₀ l₀ u₀.wz))
  refine ⟨H,_,_,_,_,_,_,divide clk.law (cst v y) k₀ m₀,divide clk.law (cst u m) k₀ m₀,
    div_ne_zero u₀.wz r₀,?_,frame.scalar⟩
  rw [div_pow,h,div_pow,add_div,div_self (pow_ne_zero _ r₀)]

end
end Three.RightPhysical
