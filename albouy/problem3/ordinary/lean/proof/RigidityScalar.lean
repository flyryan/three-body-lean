import ClosureFinal

/-! One edge under a derivation with common second-order acceleration coefficients and affine inverse-cube rates. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {a b c d p q t s x y z k l u v w r f g : E} {D : E → E}


structure Rate (D : E → E) (a b p q x y f : E) : Prop where
  nz : f≠0
  bound : x^2≤y
  radial : D x=y-2*x^2+a+b*x
  square : D y=2*a*x+2*b*y-2*x*y
  cube : D f= -(3*x)*f
  affine : D f=p+q*f

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma num_three (l : Law D) : D 3=0 := by
  have a : D (2+1)=0 := by rw [l.add,dif_two l,l.one,zero_add]
  norm_num at a
  exact a

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma num_five (l : Law D) : D 5=0 := by
  have a : D (2+3)=0 := by rw [l.add,dif_two l,num_three l,zero_add]
  norm_num at a
  exact a

lemma Rate.cross (i : Rate D a b p q x y f) : p= -(3*x+q)*f := by
  linear_combination i.cube-i.affine

lemma Rate.same (i : Rate D a b p q x y f) (j : Rate D a b p q t s g) :
    f=g → x=t := by
  rintro rfl
  apply mul_right_cancel₀ i.nz
  linear_combination (i.cube-j.cube)/3

lemma Rate.collapse (i : Rate D a b p q x y f) (j : Rate D a b p q t s g) (n : p=0) :
    x=t := by
  have h := (mul_eq_zero.mp (i.cross.symm.trans n)).resolve_right i.nz
  have k := (mul_eq_zero.mp (j.cross.symm.trans n)).resolve_right j.nz
  linear_combination (k-h)/3

lemma Rate.equal (i : Rate D a b p q x y f) (j : Rate D a b p q t s g) (n : p≠0) :
    x=t → f=g := by
  rintro rfl
  have z := left_ne_zero_of_mul (i.cross.symm.trans_ne n)
  exact mul_left_cancel₀ z (i.cross.symm.trans j.cross)

end
end Three.Rigidity
