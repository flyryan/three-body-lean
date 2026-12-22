import RigidityPlane

/-! A linear bijection between formal changes of pair forces and the angular kernel at a triangle. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


lemma coefficients (m : Data) (g : ℝ →+* E) (a b c : E) :
    ∃ f : Edge → E, aa m g f=a ∧ ab m g f=b ∧ ba m g f=c := by
  let u := c/g m.m₁
  let v := b/g m.m₃
  let z := (-(a+(g m.m₁+g m.m₂)*u))/g m.mass
  have r : g m.mass*z= -(a+(g m.m₁+g m.m₂)*u) :=
    mul_div_cancel₀ _ ((map_ne_zero_iff g g.injective).mpr m.mass_pos.ne')
  rw [Data.mass,map_add,map_add] at r
  refine ⟨fun e => match e with | .x => z+u | .y => z+v | .z => z,?_,?_,?_⟩
  · change -(g m.m₁+g m.m₂)*(z+u)-g m.m₃*z=a
    linear_combination -r
  · change g m.m₃*(z+v-z)=b
    rw [add_sub_cancel_left]
    exact mul_div_cancel₀ _ ((map_ne_zero_iff g g.injective).mpr m.h₃.ne')
  change g m.m₁*(z+u-z)=c
  rw [add_sub_cancel_left]
  exact mul_div_cancel₀ _ ((map_ne_zero_iff g g.injective).mpr m.h₁.ne')

lemma from_mix (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (h : Sphere.spin m g Q (mix Q a b c d)=0) :
    ∃ f, mix Q a b c d=pull m g f Q := by
  obtain ⟨f,i,j,k⟩ := coefficients m g a b c
  have t := horizontal m g f Q
  rw [pull,i,j,k,momentum] at t
  rw [momentum] at h
  have y := (smul_eq_zero.mp t).resolve_right n
  have z := (smul_eq_zero.mp h).resolve_right n
  have u : d=bb m g f := by
    apply mul_left_cancel₀ ((map_ne_zero_iff g g.injective).mpr
      (mul_pos m.h₁ m.h₃).ne')
    unfold skew at y z
    linear_combination z-y
  exact ⟨f,by rw [pull,i,j,k,u]⟩

lemma represent [LinearOrder E] [IsStrictOrderedRing E] (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (h : Sphere.spin m g Q W=0) : ∃ f, W=pull m g f Q := by
  obtain ⟨j,k⟩ := plane_of_spin n h
  obtain ⟨a,b,p⟩ := Jacobi.span j n
  obtain ⟨c,d,q⟩ := Jacobi.span k n
  have l : W=mix Q a b c d := by
    have t := sub_eq_iff_eq_add.mp (sub_eq_zero.mp p)
    have u := sub_eq_iff_eq_add.mp (sub_eq_zero.mp q)
    rw [add_comm] at t u
    funext i
    rcases i with e|e
    · exact congrFun t e
    exact congrFun u e
  rw [l] at h ⊢
  exact from_mix n h

end
end Three.Rigidity
