import OvalFinal

/-! A partial specialization on ordinary field expressions, allowing composition without irrelevant choices of denominators. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E F G : Type} [Field E] [Field F] [Field G]
  {c : ℝ →+* E} {g : ℝ →+* F} {b : ℝ →+* G}
  {x u : E} {y v : F}


structure Link (c : ℝ →+* E) (g : ℝ →+* F) where
  rel : E → F → Prop
  const : ∀ r, rel (c r) (g r)
  plus : ∀ {x y u v}, rel x y → rel u v → rel (x+u) (y+v)
  times : ∀ {x y u v}, rel x y → rel u v → rel (x*u) (y*v)
  inverse : ∀ {x y}, rel x y → y≠0 → rel x⁻¹ y⁻¹
  vanish : ∀ {x y}, rel x y → x=0 → y=0

namespace Link

variable (k : Link c g)
lemma zero : k.rel 0 0 := by simpa only [map_zero] using k.const 0
lemma one : k.rel 1 1 := by simpa only [map_one] using k.const 1
lemma two : k.rel 2 2 := by simpa only [map_ofNat] using k.const 2
lemma neg (a : k.rel x y) : k.rel (-x) (-y) := by
  simpa only [map_neg,map_one,neg_one_mul] using k.times (k.const (-1)) a
lemma sub (a : k.rel x y) (h : k.rel u v) : k.rel (x-u) (y-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact k.plus a (k.neg h)
lemma div (a : k.rel x y) (h : k.rel u v) (s : v≠0) : k.rel (x/u) (y/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact k.times a (k.inverse h s)
lemma nz (a : k.rel x y) (p : y≠0) : x≠0 := fun z => p (k.vanish a z)

def comp (l : Link g b) : Link c b where
  rel x z := ∃ y, k.rel x y ∧ l.rel y z
  const r := ⟨_,k.const r,l.const r⟩
  plus := by
    rintro _ _ _ _ ⟨_,u,v⟩ ⟨_,m,n⟩
    exact ⟨_,k.plus u m,l.plus v n⟩
  times := by
    rintro _ _ _ _ ⟨_,u,v⟩ ⟨_,m,n⟩
    exact ⟨_,k.times u m,l.times v n⟩
  inverse := by
    rintro _ _ ⟨_,u,v⟩ a
    exact ⟨_,k.inverse u (l.nz v a),l.inverse v a⟩
  vanish := by
    rintro _ _ ⟨_,u,v⟩ a
    exact l.vanish v (k.vanish u a)

def ofShare {A : Type} [CommRing A] {φ : A →+* E} {ψ : A →+* F}
    (h : RingHom.ker φ≤RingHom.ker ψ) (a : ∀ r, Share φ ψ (c r) (g r)) : Link c g :=
  ⟨Share φ ψ,a,Share.add,Share.mul,fun e n => e.inv h n,fun e => e.vanish h⟩

end Link

end
end Three.Place
