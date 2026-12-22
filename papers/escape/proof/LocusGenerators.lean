import LocusTransverse

/-! A basis of polynomials and allowed inverses suffices. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {A : Type*} [CommRing A] {E : Type*} [Field E]
    {i : A →+* E} {p a b q : A} {x y u t : E}
variable (j : Function.Injective i) (h : Prime p)
include j h


lemma atPrime_le {T : Subring E} (v : ∀ x, i x∈T)
    (z : ∀ x, ¬p∣x → (i x)⁻¹∈T) : atPrime i h≤T := by
  rintro x ⟨a,b,l,e⟩
  have d := T.mul_mem (v a) (z b l)
  rwa [←e,mul_inv_cancel_right₀ (nz j l)] at d

lemma atPrime_cart [IsDomain A] : atPrime i h≤(fraction j).range := by
  apply atPrime_le j h
  · exact fun x => ⟨_,fraction.of j x⟩
  · intro x _
    exact ⟨(algebraMap A (FractionRing A) x)⁻¹,by rw [map_inv₀,fraction.of]⟩

lemma atPrime_inv (f : IsUnit a) : (i a)⁻¹∈atPrime i h :=
  inverse j h (fun l => h.not_dvd_one (dvd_trans l f.dvd))

lemma fromUnits {k : Type*} [Field k] (v : k →+* A) {b : k} (s : b≠0) :
    (i (v b))⁻¹∈atPrime i h := atPrime_inv j h ((isUnit_iff_ne_zero.mpr s).map v)

lemma integers [CharZero E] {k : Type*} [Field k] [CharZero k] (v : k →+* A) (n : ℕ) :
    ((n:E)+1)⁻¹∈atPrime i h := by
  have b : (n:k)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  simpa using fromUnits j h v b

end
end Three.Locus
