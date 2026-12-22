import LogPoleFinal

/-! Rational functions regular at one prime, in the ambient coefficient field. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {A : Type*} [CommRing A] {E : Type*} [Field E]
    {i : A →+* E} {p a b q : A} {x y u t : E}


lemma nz (j : Function.Injective i) (l : ¬p∣a) : i a≠0 :=
  (map_ne_zero_iff _ j).mpr (fun y => l (y.symm ▸ dvd_zero _))

lemma denom (h : Prime p) (a b : A) (k : ¬p∣a) (e : ¬p∣b) : ¬p∣a*b :=
  fun u => (h.dvd_or_dvd u).elim k e

def atPrime (i : A →+* E) (h : Prime p) : Subring E where
  carrier := {x | ∃ a b : A, ¬p∣b ∧ x*i b=i a}
  zero_mem' := ⟨0,1,h.not_dvd_one,by rw [zero_mul,map_zero]⟩
  one_mem' := ⟨1,1,h.not_dvd_one,one_mul _⟩
  add_mem' := by
    rintro x y ⟨u,v,l,a⟩ ⟨r,s,k,b⟩
    refine ⟨u*s+r*v,v*s,denom h _ _ l k,?_⟩
    rw [map_mul,map_add,map_mul,map_mul]
    linear_combination i s*a+i v*b
  mul_mem' := by
    rintro x y ⟨u,v,l,a⟩ ⟨r,s,k,b⟩
    refine ⟨u*r,v*s,denom h _ _ l k,?_⟩
    rw [map_mul,map_mul,←a,←b]
    ring
  neg_mem' := by
    rintro x ⟨u,v,l,a⟩
    exact ⟨-u,v,l,by rw [neg_mul,a,map_neg]⟩

lemma image (i : A →+* E) (h : Prime p) (a : A) : i a∈atPrime i h :=
  ⟨a,1,h.not_dvd_one,by rw [map_one,mul_one]⟩

lemma inverse (j : Function.Injective i) (h : Prime p) (l : ¬p∣a) :
    (i a)⁻¹∈atPrime i h :=
  ⟨1,a,l,by rw [inv_mul_cancel₀ (nz j l),map_one]⟩

end
end Three.Locus
