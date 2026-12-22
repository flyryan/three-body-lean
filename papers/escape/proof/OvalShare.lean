import OvalGeneric

/-! Specialize rational expressions only where their denominators remain nonzero. No extension of a homomorphism to an entire fraction field is used. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {A E F : Type} [CommRing A] [Field E] [Field F]
  {φ : A →+* E} {ψ : A →+* F} {x u : E} {y v : F}


def Share (φ : A →+* E) (ψ : A →+* F) (x : E) (y : F) :=
  ∃ a b : A, ψ b≠0 ∧ φ a=x*φ b ∧ ψ a=y*ψ b

namespace Share

lemma common (φ : A →+* E) (ψ : A →+* F) (a : A) : Share φ ψ (φ a) (ψ a) :=
  ⟨a,1,by rw [map_one];exact one_ne_zero,by rw [map_one,mul_one],by rw [map_one,mul_one]⟩
lemma zero : Share φ ψ 0 0 := by simpa using common φ ψ 0
lemma one : Share φ ψ 1 1 := by simpa using common φ ψ 1
lemma two : Share φ ψ 2 2 := by simpa only [map_ofNat] using common φ ψ 2

lemma add (a : Share φ ψ x y) (b : Share φ ψ u v) : Share φ ψ (x+u) (y+v) := by
  obtain ⟨p,q,n,i,j⟩ := a
  obtain ⟨r,s,m,h,k⟩ := b
  refine ⟨p*s+r*q,q*s,by rw [map_mul];exact mul_ne_zero n m,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,i,h];ring
  rw [map_add,map_mul,map_mul,map_mul,j,k];ring

lemma neg (a : Share φ ψ x y) : Share φ ψ (-x) (-y) := by
  obtain ⟨p,q,n,i,j⟩ := a
  exact ⟨-p,q,n,by rw [map_neg,i,neg_mul],by rw [map_neg,j,neg_mul]⟩

lemma sub (a : Share φ ψ x y) (b : Share φ ψ u v) : Share φ ψ (x-u) (y-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact a.add b.neg

lemma mul (a : Share φ ψ x y) (b : Share φ ψ u v) : Share φ ψ (x*u) (y*v) := by
  obtain ⟨p,q,n,i,j⟩ := a
  obtain ⟨r,s,m,h,k⟩ := b
  refine ⟨p*r,q*s,by rw [map_mul];exact mul_ne_zero n m,?_,?_⟩
  · rw [map_mul,map_mul,i,h];ring
  rw [map_mul,map_mul,j,k];ring

lemma vanish (a : Share φ ψ x y) (h : RingHom.ker φ≤RingHom.ker ψ)
    (e : x=0) : y=0 := by
  obtain ⟨p,q,n,i,j⟩ := a
  have k : ψ p=0 := h (show p∈RingHom.ker φ from i.trans (by rw [e,zero_mul]))
  exact (mul_eq_zero.mp (j.symm.trans k)).resolve_right n

lemma liftNZ (a : Share φ ψ x y) (h : RingHom.ker φ≤RingHom.ker ψ)
    (e : y≠0) : x≠0 := fun l => e (a.vanish h l)

lemma inv (a : Share φ ψ x y) (h : RingHom.ker φ≤RingHom.ker ψ)
    (e : y≠0) : Share φ ψ x⁻¹ y⁻¹ := by
  have z := a.liftNZ h e
  obtain ⟨p,q,n,i,j⟩ := a
  exact ⟨q,p,by rw [j];exact mul_ne_zero e n,by rw [i,inv_mul_cancel_left₀ z],
    by rw [j,inv_mul_cancel_left₀ e]⟩

lemma div (a : Share φ ψ x y) (b : Share φ ψ u v) (h : RingHom.ker φ≤RingHom.ker ψ)
    (e : v≠0) : Share φ ψ (x/u) (y/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact a.mul (b.inv h e)
end Share

end
end Three.Oval
