import OvalMember

/-! The two axial columns specialize together even if one vanishes. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {A E F : Type} [CommRing A] [Field E] [Field F]
  {φ : A →+* E} {ψ : A →+* F} {x u : E} {y v : F}


variable [CharZero F]

lemma half {φ : A →+* E} {ψ : A →+* F} (h : RingHom.ker φ≤RingHom.ker ψ)
    (p : Share φ ψ x y) : Share φ ψ (x/2) (y/2) :=
  p.div Share.two h two_ne_zero

lemma arrangePair (e : RingHom.ker φ≤RingHom.ker ψ) (t : Edge)
    {a b : V E} {c d : V F} (h : Together φ ψ a c) (k : Together φ ψ b d) :
    Together φ ψ (arrange t a b) (arrange t c d) := by
  rintro (i|i)
  · cases t
    · exact h i
    · exact half e ((k i).sub (h i))
    exact half e ((h i).add (k i))
  cases t
  · exact half e ((k i).sub (h i))
  · exact h i
  exact half e ((h i).sub (k i))

omit [CharZero F] in
lemma arranged [CharZero E] (t : Edge) (p : Bool → V E) (j) :
    Axial.axis t j (arrange t (p false) (p true))=p j := by
  cases j
  · exact (base_alt _ _ _).1
  exact (base_alt _ _ _).2

omit [CharZero F] in
lemma joinAxes [CharZero E] (t : Edge) (q : Idx → E) :
    arrange t (Axial.axis t false q) (Axial.axis t true q)=q :=
  Stretch.unique (t:=t) (base_alt _ _ _).1 (base_alt _ _ _).2

end
end Three.Oval
