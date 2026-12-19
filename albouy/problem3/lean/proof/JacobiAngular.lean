import JacobiShape

/-! The oriented area changes in its own direction at zero angular momentum.
No frame or planar solution assumption is needed. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {x y u w : V E} {s : E} {D : E → E}

lemma planar (l : x ×₃ u+y ×₃ w=0) :
    (x ×₃ y) ⋆₃ u=0 ∧ (x ×₃ y) ⋆₃ w=0 := by
  have p := congrArg (dot3 y) l
  have q := congrArg (dot3 x) l
  rw [dot_add,dot_comm y (y ×₃ w),cross_dot_l,add_zero,dot_cycle,cross_flip y,
    dot_zero] at p
  rw [dot_add,dot_comm x (x ×₃ u),cross_dot_l,zero_add,dot_cycle,dot_zero] at q
  rw [show (-(x ×₃ y)) ⋆₃ u= -((x ×₃ y) ⋆₃ u) by simp [dot3];ring,
    neg_eq_zero] at p
  exact ⟨p,q⟩

lemma parallel (d : Law D) (l : x ×₃ (D ∘ x)+y ×₃ (D ∘ y)=0) :
    (x ×₃ y) ×₃ (D ∘ (x ×₃ y))=0 := by
  obtain ⟨p,q⟩ := planar l
  rw [dif_cross d,cross_sum,double_cross,double_cross,p,q,cross_dot_l,cross_dot_r]
  simp

lemma Area.derivative [CharZero E] (a : Area x y s)
    (d : Law D) (l : x ×₃ (D ∘ x)+y ×₃ (D ∘ y)=0) :
    D s*D s=(D ∘ (x ×₃ y)) ⋆₃ (D ∘ (x ×₃ y)) := by
  have b := congrArg D a.sq
  rw [prodD d,dif_sq d] at b
  have k : (x ×₃ y) ⋆₃ (D ∘ (x ×₃ y))=s*D s := by linear_combination -b/2
  have r := cross_sq (x ×₃ y) (D ∘ (x ×₃ y))
  rw [parallel d l,zero_dot,←a.sq,k] at r
  apply mul_left_cancel₀ (mul_ne_zero a.nz a.nz)
  linear_combination r

lemma lagrange (x y u w : V E) :
    (x ×₃ y) ⋆₃ (u ×₃ w)=(x ⋆₃ u)*(y ⋆₃ w)-(x ⋆₃ w)*(y ⋆₃ u) := by
  rw [←dot_cycle,double_cross,dot_sub,dot_mul,dot_mul]
  ring

lemma norm_add (x y : V E) : size x y+2*(x ⋆₃ y)=(x+y) ⋆₃ (x+y) := by
  rw [size,add_dot,dot_add,dot_add,dot_comm y x]
  ring

lemma energy (x y u w : V E) :
    (x ⋆₃ u-y ⋆₃ w)^2+(x ⋆₃ w+y ⋆₃ u)^2+
      ((u ×₃ y+x ×₃ w) ⋆₃ (u ×₃ y+x ×₃ w))+
      ((x ×₃ u+y ×₃ w) ⋆₃ (x ×₃ u+y ×₃ w))=size x y*size u w := by
  rw [←norm_add,←norm_add]
  simp only [size,cross_sq,lagrange,dot_comm u x,dot_comm u y,dot_comm y x]
  ring

end
end Three.Jacobi
