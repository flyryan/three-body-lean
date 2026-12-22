import UmbilicPole

/-! Two distinct binary directions. The intersection of both tangent
planes on a unit sphere has no real point. The horizontal coordinates
of any common formal point are determined by the two directions. -/
namespace Three.Umbilic
noncomputable section
open Pole

variable {E : Type} [Field E] {D : E → E} {x y u : V E} {R : Subring E}
  {Q : Ideal R} {a : E}

def outer (x y : V E) := (1+x ⋆₃ y)⁻¹ • (x+y)

lemma fixed_outer (d : Law D) (h : D ∘ x=0) (k : D ∘ y=0) : D ∘ outer x y=0 := by
  rw [outer,dif_const_smul d (killInv d (by rw [d.add,d.one,applied d h k,zero_add])),
    dif_add d,h,k,zero_add,smul_zero]

lemma outer_flat (i : x 2=0) (j : y 2=0) : outer x y 2=0 := by
  rw [outer,Pi.smul_apply,Pi.add_apply,i,j,zero_add,smul_zero]

lemma meet [LinearOrder E] [IsStrictOrderedRing E]
    (i : x ⋆₃ x=1) (j : y ⋆₃ y=1) (k : (x ×₃ y) 2≠0) :
    x ⋆₃ outer x y=1 ∧ y ⋆₃ outer x y=1 ∧ 1<outer x y ⋆₃ outer x y := by
  obtain ⟨u,v⟩ := strict i j k
  have p : 0<1+x ⋆₃ y := by linarith
  have h : x ⋆₃ outer x y=1 := by
    rw [outer,dot_mul,dot_add,i,inv_mul_cancel₀ p.ne']
  have l : y ⋆₃ outer x y=1 := by
    rw [outer,dot_mul,dot_add,j,dot_comm y,add_comm (x ⋆₃ y),inv_mul_cancel₀ p.ne']
  refine ⟨h,l,?_⟩
  conv_rhs => lhs;unfold outer
  rw [mul_dot,add_dot,h,l,←div_eq_inv_mul,lt_div_iff₀ p]
  linarith

namespace Pole.Vanish
lemma remove {z : E} (v : Vanish Q (a*z)) (h : a⁻¹∈R) (n : a≠0) : Vanish Q z := by
  simpa only [inv_mul_cancel_left₀ n] using v.lmul h

lemma horizontal (h : Members R x) (k : Members R y) (f : x 2=0) (g : y 2=0)
    (n : (x ×₃ y) 2≠0) (t : ((x ×₃ y) 2)⁻¹∈R)
    (b : Vanish Q (x ⋆₃ u)) (c : Vanish Q (y ⋆₃ u)) :
    Vanish Q (u 0) ∧ Vanish Q (u 1) := by
  have z (l) (w : Vanish Q ((x ×₃ y) 2*u l)) := w.remove t n
  simp only [dot3,f,g,zero_mul,add_zero] at b c
  constructor
  · apply z
    convert (b.lmul (k 1)).sub (c.lmul (h 1)) using 1
    change (x 0*y 1-x 1*y 0)*u 0=_
    ring
  apply z
  convert (c.lmul (h 0)).sub (b.lmul (k 0)) using 1
  change (x 0*y 1-x 1*y 0)*u 1=_
  ring

end Pole.Vanish
end
end Three.Umbilic
