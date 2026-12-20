import JacobiAngular

/-! The speed identity works for every horizontal derivation. Applying it to
the commutator of a velocity variation and time proves that the velocity
variation survives in shape coordinates. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {x y u w : V E} {s : E} {D : E → E}

lemma first (d : Law D) (x y : V E) (s : E) :
    (D ∘ shape x y s) 0=2*(x ⋆₃ (D ∘ x)-y ⋆₃ (D ∘ y)) := by
  change D (x ⋆₃ x-y ⋆₃ y)=_
  rw [d.sub,dif_sq d,dif_sq d,mul_sub]

lemma second (d : Law D) (x y : V E) (s : E) :
    (D ∘ shape x y s) 1=2*(x ⋆₃ (D ∘ y)+y ⋆₃ (D ∘ x)) := by
  change D (2*(x ⋆₃ y))=_
  rw [prodD d,dif_two d,zero_mul,zero_add,dif_dot d,dot_comm _ y,add_comm]

lemma Area.speed [CharZero E] (a : Area x y s)
    (d : Law D) (l : x ×₃ (D ∘ x)+y ×₃ (D ∘ y)=0) :
    (D ∘ shape x y s) ⋆₃ (D ∘ shape x y s)=4*size x y*size (D ∘ x) (D ∘ y) := by
  have t := energy x y (D ∘ x) (D ∘ y)
  rw [l,zero_dot,←dif_cross d,←a.derivative d l] at t
  have r : (D ∘ shape x y s) 2=2*D s := by
    change D (2*s)=_
    rw [prodD d,dif_two d,zero_mul,zero_add]
  rw [dot3,first d,second d,r]
  linear_combination 4*t

lemma Area.detect [LinearOrder E] [IsStrictOrderedRing E] (a : Area x y s)
    (d : Law D) (l : x ×₃ (D ∘ x)+y ×₃ (D ∘ y)=0) (v : D ∘ shape x y s=0) :
    D ∘ x=0 ∧ D ∘ y=0 := by
  have t := a.speed d l
  rw [v,zero_dot] at t
  have r := (mul_eq_zero.mp t.symm).resolve_left (mul_ne_zero (by norm_num) a.positive.ne')
  have p := (add_eq_zero_iff_of_nonneg (nn (D ∘ x)) (nn (D ∘ y))).mp r
  exact ⟨by by_contra h;exact (Umbilic.pos h).ne' p.1,
    by by_contra h;exact (Umbilic.pos h).ne' p.2⟩

lemma Area.active [LinearOrder E] [IsStrictOrderedRing E] {Z F : E → E}
    (a : Area x y s) (f : Law F) (z : Law Z)
    (l : x ×₃ (F ∘ x)+y ×₃ (F ∘ y)=0) (p : Z ∘ x=0) (q : Z ∘ y=0)
    (w : ¬(Z ∘ (F ∘ x)=0 ∧ Z ∘ (F ∘ y)=0)) :
    Z ∘ (F ∘ shape x y s)≠0 := by
  intro k
  have r := congrArg (fun v : V E => Z ∘ v) l
  change Z ∘ (x ×₃ (F ∘ x)+y ×₃ (F ∘ y))=Z ∘ (0 : V E) at r
  rw [dif_add z,dif_cross z,dif_cross z,p,q,zero_cross,zero_cross,zero_add,
    zero_add,dif_zero z,←fix_br f p,←fix_br f q] at r
  rw [←fix_br f (a.fixed z p q)] at k
  rw [←fix_br f p,←fix_br f q] at w
  exact w (a.detect (law_bracket z f) r k)

end
end Three.Jacobi
