import SpinReadEnergy

/-! Newtonian forces in split coordinates. -/
namespace Three.SpinRead
noncomputable section
open RealPhase RealPhase.Fibre RealPhase.Data ZPlane
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {F : E → E}

namespace Record
variable (r : Record m h ℓ S φ F A g)
include r

omit [CharZero E] in
lemma force₁ :
    A.plus (F ∘ speed₁ φ)= -(g.a*(g.site A m h φ).fx) := by
  have e : F ∘ speed₁ φ=φ ∘ (m.derivative ∘ edgeV .x) := funext fun _ => r.flow _
  rw [e,m.force_left,g.sum_parts A m φ h,Body.fx]
  simp only [tri,r.column₁,show (g.site A m h φ).a=g.dir from rfl]
  ring

omit [CharZero E] in
lemma force₂ :
    A.plus (F ∘ speed₂ φ)= -(g.c*(g.site A m h φ).fx+g.b*(g.site A m h φ).fr) := by
  have e : F ∘ speed₂ φ=φ ∘ (m.derivative ∘ edgeV .y) := funext fun _ => r.flow _
  rw [e,m.force_right,g.sum_parts A m φ h,Body.fx,Body.fr]
  simp only [tri,r.column₂,show (g.site A m h φ).a=g.dir from rfl,
    show (g.site A m h φ).b=g.alt from rfl]
  ring

lemma du : F (F (g.site A m h φ).x)= -(g.site A m h φ).fx := by
  have p : A.plus (speed₁ φ)=g.a*F (g.site A m h φ).x := by
    rw [r.dx,Axes.plus,Axes.plus,←A.comp_scale,g.left]
  have t := congrArg F p
  rw [r.frame.dplus r.law,r.force₁,prodD r.law,(r.toFits.constant r.real).a,zero_mul,
    zero_add,←mul_neg] at t
  exact mul_left_cancel₀ g.na t.symm

lemma dv : F (F (g.site A m h φ).r)= -(g.site A m h φ).fr := by
  have p : A.plus (speed₂ φ)=g.c*F (g.site A m h φ).x+g.b*F (g.site A m h φ).r := by
    rw [r.dx,r.dr,Axes.plus,Axes.plus,Axes.plus,←A.comp_scale,←A.comp_scale,←A.comp_add,g.right]
  have t := congrArg F p
  rw [r.frame.dplus r.law,r.force₂,r.law.add,prodD r.law,prodD r.law,
    (r.toFits.constant r.real).c,(r.toFits.constant r.real).b,r.du] at t
  apply mul_left_cancel₀ g.nb
  linear_combination -t

end Record

end
end Three.SpinRead
