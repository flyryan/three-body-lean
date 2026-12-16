module

public import ThreeBody.SpatialGaloisPrime

/-! # An automorphism over the rationals inducing the 71st power map -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71

open NumberField
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Pick a reduction in characteristic 71 and an automorphism over ℚ
that induces the 71st power map on all integral elements. -/
theorem with_frobenius {P : Prop}
    (useF : ∀ (F : Type) [Field F] [CharP F 71] (ρ : 𝓞 K →+* F)
      (σ : K ≃ₐ[ℚ] K), (∀ a : 𝓞 K, ρ ((galRestrict ℤ ℚ K (𝓞 K)) σ a)=(ρ a)^71) → P) :
    P := by
  obtain ⟨Q,hq,hne,he⟩ := prime_above K
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hne
  have : Q.IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (𝓞 K ⧸ Q))
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  have : CharP (𝓞 K ⧸ Q) 71 := quotient_char he
  let : MulSemiringAction (K ≃ₐ[ℚ] K) (𝓞 K) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have : Algebra.IsInvariant ℤ (𝓞 K) (K ≃ₐ[ℚ] K) :=
    Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  obtain ⟨σ,hs⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) Q
  apply useF (𝓞 K ⧸ Q) (Ideal.Quotient.mk Q) σ
  intro a
  rw [←map_pow,Ideal.Quotient.eq]
  have h := hs a
  rw [quotient_size he] at h
  exact h

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
