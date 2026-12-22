import LocusDivision

/-! The prime generates the unique maximal ideal and its quotient is reduced. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {A : Type*} [CommRing A] {E : Type*} [Field E]
    {i : A →+* E} {p a b q : A} {x y u t : E}
variable (j : Function.Injective i) (h : Prime p)
include j h


lemma contract (a : A) (k : Multiple (atPrime i h) (i p) (i a)) : p∣a := by
  obtain ⟨x,⟨b,c,l,e⟩,g⟩ := k
  have y : a*c=p*b := j (by rw [map_mul,map_mul,g,mul_assoc,e])
  exact (h.dvd_or_dvd (show p∣a*c from ⟨b,y⟩)).resolve_right l

lemma dichotomy (l : x∈atPrime i h) :
    x⁻¹∈atPrime i h ∨ Multiple (atPrime i h) (i p) x := by
  obtain ⟨a,b,hb,e⟩ := l
  by_cases ha : p∣a
  · obtain ⟨v,rfl⟩ := ha
    right
    refine ⟨i v*(i b)⁻¹,(atPrime i h).mul_mem (image i h v) (inverse j h hb),?_⟩
    rw [←mul_assoc,←map_mul,←e,mul_inv_cancel_right₀ (nz j hb)]
  · have z := nz j ha
    have w : x≠0 := left_ne_zero_of_mul (e.symm ▸ z : x*i b≠0)
    exact Or.inl ⟨b,a,ha,by rw [←e,inv_mul_cancel_left₀ w]⟩

lemma no_one : ¬Multiple (atPrime i h) (i p) 1 := by
  intro e
  exact h.not_dvd_one (contract j h 1 (by rw [map_one];exact e))

lemma nonunit : (i p)⁻¹∉atPrime i h := by
  intro e
  exact no_one j h ⟨_,e,(mul_inv_cancel₀ ((map_ne_zero_iff _ j).mpr h.ne_zero)).symm⟩

lemma reduced : Reduced (atPrime i h) (i p) := by
  intro x l n b
  rcases dichotomy j h l with u|r
  · obtain ⟨v,e,g⟩ := b
    by_cases z : x=0
    · exact ⟨0,(atPrime i h).zero_mem,by rw [z,mul_zero]⟩
    apply (no_one j h ?_).elim
    exact ⟨_,(atPrime i h).mul_mem e ((atPrime i h).pow_mem u n),
      by rw [←mul_assoc,←g,←mul_pow,mul_inv_cancel₀ z,one_pow]⟩
  · exact r

end
end Three.Locus
