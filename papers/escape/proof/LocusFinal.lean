import LocusExtension

/-! Polynomiality from the two types of local tests. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {A : Type*} [CommRing A] {E : Type*} [Field E]
    {i : A →+* E} {p a b q : A} {x y u t : E}


variable [IsDomain A] [UniqueFactorizationMonoid A] [CharZero E]

theorem criterion {k : Type*} [Field k] [CharZero k] (ι : k →+* A)
    (j : Function.Injective i) (m : y∈(fraction j).range)
    (s : ∀ p : A, ∀ h : Prime p, y∈atPrime i h ∨
      (i p*y∈atPrime i h ∧
        ∃ (D : E → E) (x b : E) (a : A), Law D ∧
        (∀ v, D (i v)∈atPrime i h) ∧ D (i p)=i a ∧ (¬p∣a) ∧
        x∈(fraction j).range ∧ b∈atPrime i h ∧ D x=y+b*x)) : y∈i.range := by
  apply polynomial j m
  intro p h
  rcases s p h with r|⟨z,D,x,b,a,d,v,k,w,f,l,t⟩
  · exact r
  · exact residue d (stable j h d v) (image i h p) (integers j h ι)
      (k.symm ▸ nz j w) (k.symm ▸ inverse j h w) (clear j h f) l z t

end
end Three.Locus
