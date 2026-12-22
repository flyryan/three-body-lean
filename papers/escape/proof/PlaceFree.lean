import PlaceLink

/-! A coordinate moved by a derivation can be assigned any value by a partial specialization that fixes the field of constants. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E} {x y z : E}


open Polynomial
theorem freely [CharZero E] (d : Delta c D) (a : D x≠0) (y : E) :
    ∃ k : Link c c, (∀ z, D z=0 → k.rel z z) ∧ k.rel x y := by
  let K := d.law.ker
  let f : K[X] →+* E := eval₂RingHom K.subtype x
  let g : K[X] →+* E := eval₂RingHom K.subtype y
  have h : RingHom.ker f≤RingHom.ker g := by
    intro p b
    have t := Fibre.free_eval (j:=K.subtype) (fun _ _ e => Subtype.ext e)
      d.law (fun r => r.property) a p (show f p=0 from b)
    rw [t]
    exact (RingHom.ker g).zero_mem
  have s (z) (l : D z=0) : Share f g z z := by
    have e := Share.common f g (C (⟨z,l⟩ : K))
    change Share f g (eval₂ K.subtype x (C _)) (eval₂ K.subtype y (C _)) at e
    rwa [eval₂_C,eval₂_C] at e
  refine ⟨Link.ofShare h (fun r => s _ (d.fixed r)),s,?_⟩
  have e := Share.common f g X
  change Share f g (eval₂ K.subtype x X) (eval₂ K.subtype y X) at e
  rw [eval₂_X,eval₂_X] at e
  exact e

end
end Three.Place
