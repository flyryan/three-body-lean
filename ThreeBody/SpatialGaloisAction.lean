module

public import ThreeBody.SpatialGaloisRoots
public import ThreeBody.SpatialGaloisFrobenius
public import ThreeBody.SpatialCriticalSwap

/-! # Tracking the Galois action through the reduction of every root -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

open NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F]

variable {ρ : 𝓞 K →+* F} {σ : K ≃ₐ[ℚ] K}

/-- The quotient representation also transports nonintegral roots. -/
lemma Reduces.move {x : K} {u : F}
    (hs : ∀ z : 𝓞 K, ρ ((galRestrict ℤ ℚ K (𝓞 K)) σ z)=(ρ z)^71)
    (hr : Reduces (algebraMap (𝓞 K) K) ρ x u) :
    Reduces (algebraMap (𝓞 K) K) ρ (σ x) (u^71) := by
  obtain ⟨a,b,hb,hx,hu⟩ := hr
  refine ⟨galRestrict ℤ ℚ K (𝓞 K) σ a,galRestrict ℤ ℚ K (𝓞 K) σ b,?_,?_,?_⟩
  · rw [hs]
    exact pow_ne_zero _ hb
  · rw [algebraMap_galRestrict_apply,algebraMap_galRestrict_apply,←map_mul,hx]
  rw [hs,hs,←mul_pow,hu]

lemma track_power {ι : Type} (x : ι → K) (a : ι → F) (π : Equiv.Perm ι)
    (ha : ∀ i, Reduces (algebraMap (𝓞 K) K) ρ (x i) (a i))
    (hs : ∀ z : 𝓞 K, ρ ((galRestrict ℤ ℚ K (𝓞 K)) σ z)=(ρ z)^71)
    (he : ∀ i, x (π i)=σ (x i)) (n : ℕ) (i : ι) :
    a ((π^n) i) = (fun z : F => z^71)^[n] (a i) := by
  have step (j : ι) : a (π j)=a j^71 := by
    have hu := Reduces.move hs (ha j)
    rw [←he] at hu
    exact (ha (π j)).unique hu (IsFractionRing.injective _ _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,step,ih,Function.iterate_succ_apply']

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
