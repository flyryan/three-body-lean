import TorqueComponents

/-! One vanishing scalar projection forces a second one in the rotated direction. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {D : E → E}
  {p q r i h z w v x b y a c t : E}


lemma first_projection (d : Law D) (hr : 0<r) (hi : i≠0) (hw : w≠0)
    (j : D r=0) (e : D h=0) (k : D i=2*i)
    (g : D p= -p) (u : D x=x+z*w) (b : D w=w-z*r*x)
    (n : D q= -(2*q)+z*v) (f : D v= -(2*v)-z*r*q)
    (l : z*w= -(x+a*i)) (q₁ : q=a*(p-h)) (a₁ : a=0 ∨ a=1) :
    i*q+2*a*p*x=0 ∧ (a=0 ∨ h=0) := by
  rcases a₁ with rfl|rfl
  · rw [zero_mul] at q₁
    rw [q₁,mul_zero,mul_zero,zero_mul,zero_mul,add_zero]
    exact ⟨rfl,.inl rfl⟩
  rw [one_mul] at q₁ l
  have d₀ := congrArg D q₁
  rw [n,d.sub,g,e] at d₀
  have z₀ : z*v=p-2*h := by linear_combination d₀+2*q₁
  have f₀ : D x= -i := by rw [u,l];ring
  rw [q₁] at f
  obtain ⟨t,H⟩ := sphere d hr hi hw j e k f₀ g b f l z₀
  refine ⟨?_,.inr t⟩
  rw [q₁,t,sub_zero]
  rcases H with z|z
  · linear_combination p*z
  rw [z,mul_zero,mul_zero,zero_mul,zero_add]

lemma other_projection (d : Law D) (j : D a=0) (k : D i=2*i)
    (g : D p= -p) (u : D x=x+z*w) (n : D q= -(2*q)+z*v)
    (l : i*q+2*a*p*x=0) (t : z≠0) : i*v+2*a*p*w=0 := by
  have b := congrArg D l
  have c₂ : D 2=0 := by simpa using natural d 2
  rw [d.add,prodD d,prodD d,prodD d,prodD d,k,n,u,g,j,c₂,d.zero] at b
  apply mul_left_cancel₀ t
  linear_combination b

end
end Three.Torque
