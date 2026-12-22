import AngularGapFinal

/-! Differentiating a polynomial equation over a ring of constants. -/
namespace Three.RateBridge
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre ZPlane
variable {E : Type} [Field E] [CharZero E] {φ : Phase →+* E} {Z F : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {i j : Idx}


open Polynomial

/-- The coefficient map may have a kernel, so the nonzero condition is
imposed after evaluation of the coefficients. -/
lemma fixed {A : Type} [CommRing A] (π : A →+* E) (z : Law Z)
    (k : ∀ a, Z (π a)=0) {x : E} {f : Polynomial A}
    (h : eval₂ π x f=0) (n : f.map π≠0) : Z x=0 := by
  let B := asSubfield z.ker z.field
  let ι : A →+* B := π.codRestrict B k
  have e : B.subtype.comp ι=π := rfl
  have a : AlgebraicOver B.subtype x := by
    refine ⟨f.map ι,?_,?_⟩
    · intro c
      apply n
      rw [←e,←Polynomial.map_map,c,Polynomial.map_zero]
    rw [eval₂_map,e]
    exact h
  exact a.fixed z fun a => a.property

omit [CharZero E] in
lemma added {A : Type} [CommRing A] {π : A →+* E} (z : Law Z)
    (k : ∀ a, Z (π a)=0) {x : E} (b : Z x=0) (f : Polynomial A) :
    Z (eval₂ π x f)=0 := by
  induction f using Polynomial.induction_on with
  | C a => rw [eval₂_C,k]
  | add p q s t => rw [eval₂_add,z.add,s,t,zero_add]
  | monomial n a h => rw [pow_succ,←mul_assoc,eval₂_mul,prodD z,h,eval₂_X,b,mul_zero,zero_mul,zero_add]

end
end Three.RateBridge
