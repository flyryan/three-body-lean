import LocusLocalize

/-! Clearing a rational function at one prime and testing polynomiality globally. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {A : Type*} [CommRing A] {E : Type*} [Field E]
    {i : A →+* E} {p a b q : A} {x y u t : E}


variable [IsDomain A] (j : Function.Injective i)

lemma represent (k : x∈(fraction j).range) : ∃ a b : A, b≠0 ∧ x*i b=i a := by
  obtain ⟨y,rfl⟩ := k
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective A y
  have c := nonZeroDivisors.ne_zero hb
  refine ⟨a,b,c,?_⟩
  rw [←e,map_div₀,fraction.of,fraction.of,div_mul_cancel₀ _ ((map_ne_zero_iff _ j).mpr c)]

lemma clear [WfDvdMonoid A] (h : Prime p) (k : x∈(fraction j).range) :
    LogPole.Clears (atPrime i h) (i p) x := by
  obtain ⟨a,b,hb,e⟩ := represent j k
  obtain ⟨n,r,w,rfl⟩ := WfDvdMonoid.max_power_factor hb h.irreducible
  rw [map_mul,map_pow] at e
  exact ⟨n,a,r,w,by linear_combination e⟩

lemma polynomial [UniqueFactorizationMonoid A] (k : x∈(fraction j).range)
    (l : ∀ p : A, ∀ h : Prime p, x∈atPrime i h) : x∈i.range := by
  obtain ⟨a,b,hb,e⟩ := represent j k
  induction b using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact (hb rfl).elim
  | h₂ b u =>
    obtain ⟨v,w⟩ := isUnit_iff_exists_inv.mp u
    exact ⟨a*v,by rw [map_mul,←e,mul_assoc,←map_mul,w,map_one,mul_one]⟩
  | h₃ b p g h ih =>
    rw [map_mul,mul_left_comm] at e
    obtain ⟨a',rfl⟩ := contract j h a ⟨_,(atPrime i h).mul_mem (l p h) (image i h b),e.symm⟩
    rw [map_mul] at e
    exact ih a' g (mul_left_cancel₀ ((map_ne_zero_iff _ j).mpr h.ne_zero) e)

end
end Three.Locus
