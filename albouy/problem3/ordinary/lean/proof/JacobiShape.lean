import UmbilicFinal

/-! Homogeneous shape coordinates in a real Jacobi frame. The third component
is twice a chosen square root of the squared area. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {x y u w : V E} {s : E} {D : E → E}

def size (x y : V E) := x ⋆₃ x+y ⋆₃ y
def shape (x y : V E) (s : E) : V E := ![x ⋆₃ x-y ⋆₃ y,2*(x ⋆₃ y),2*s]

structure Area (x y : V E) (s : E) : Prop where
  nz : s≠0
  sq : s*s=(x ×₃ y) ⋆₃ (x ×₃ y)

lemma Area.radius (a : Area x y s) : shape x y s ⋆₃ shape x y s=(size x y)^2 := by
  change (x ⋆₃ x-y ⋆₃ y)*(x ⋆₃ x-y ⋆₃ y)+2*(x ⋆₃ y)*(2*(x ⋆₃ y))+
    2*s*(2*s)=(x ⋆₃ x+y ⋆₃ y)^2
  have t := a.sq
  rw [cross_sq] at t
  linear_combination 4*t

lemma rate (d : Law D) (x y : V E) :
    D (size x y)=2*(x ⋆₃ (D ∘ x)+y ⋆₃ (D ∘ y)) := by
  rw [size,d.add,dif_sq d,dif_sq d,mul_add]

lemma Area.fixed [CharZero E] (a : Area x y s) (d : Law D) (b : D ∘ x=0)
    (c : D ∘ y=0) : D ∘ shape x y s=0 := by
  have r := congrArg D a.sq
  rw [prodD d,dif_sq d,dif_cross d,b,c,zero_cross,cross_zero,zero_add,dot_zero,
    mul_zero] at r
  have t : D s=0 := (mul_eq_zero.mp (show (2*s)*D s=0 by linear_combination r)).resolve_left
    (mul_ne_zero two_ne_zero a.nz)
  apply components
  · change D (x ⋆₃ x-y ⋆₃ y)=0
    rw [d.sub,applied d b b,applied d c c,sub_zero]
  · change D (2*(x ⋆₃ y))=0
    rw [prodD d,dif_two d,applied d b c,zero_mul,mul_zero,zero_add]
  change D (2*s)=0
  rw [prodD d,dif_two d,t,zero_mul,mul_zero,zero_add]

lemma Area.positive [LinearOrder E] [IsStrictOrderedRing E] (a : Area x y s) :
    0<size x y := by
  have n : x≠0 := by
    intro i
    have e := a.sq
    rw [i,zero_cross,zero_dot] at e
    exact a.nz (mul_self_eq_zero.mp e)
  exact add_pos_of_pos_of_nonneg (Umbilic.pos n) (nn y)

end
end Three.Jacobi
