module

public import ThreeBody.SpatialGaloisDifference
public import ThreeBody.SpatialGaloisLift
public import Mathlib.NumberTheory.NumberField.Basic

/-! # All roots lift to quotients, and all their reductions are distinct -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

open NumberField

variable {l : Row} {K F : Type} [Field K] [NumberField K] [Field F] [CharP F 71]

omit [NumberField K] in
lemma reduce_root (ρ : 𝓞 K →+* F) (hl : l.map (fun z => z%71)=full)
    (hd : (Place.Strip.poly l).natDegree=401) {x : K} (hx : Place.Strip.evaluate x l=0) :
    ∃ u : F, Reduces (algebraMap (𝓞 K) K) ρ x u := by
  have hz : aeval x (form ℤ l)=0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_form,eval_form,hx]
  let c := (form ℤ l).leadingCoeff
  have hi : IsIntegral ℤ ((c:K)*x) := by
    simpa [Algebra.smul_def,c] using isIntegral_leadingCoeff_smul _ _ hz
  let b : 𝓞 K := ⟨c*x,hi⟩
  have he : (c:F)≠0 := lead_unit hl hd
  refine ⟨ρ b / (c:F),b,(c:𝓞 K),?_,?_,?_⟩
  · rwa [map_intCast]
  · rw [map_intCast]; rfl
  rw [map_intCast,mul_div_cancel₀ _ he]

section Simplicity

variable {ι : Type} {ρ : 𝓞 K →+* F} {x : ι → K} {u : ι → F}

lemma reduced_root (hl : l.map (fun z => z%71)=full)
    (hx : ∀ i, Place.Strip.evaluate (x i) l=0)
    (hu : ∀ i, Reduces (algebraMap (𝓞 K) K) ρ (x i) (u i)) (i : ι) :
    (form F full).eval (u i)=0 := by
  rw [←form_mod hl,eval_form]
  have h := (hu i).row l
  rw [hx i] at h
  exact h.zero_right (IsFractionRing.injective _ _)

theorem distinct_roots (hl : l.map (fun z => z%71)=full)
    (hx : ∀ i, Place.Strip.evaluate (x i) l=0)
    (hu : ∀ i, Reduces (algebraMap (𝓞 K) K) ρ (x i) (u i))
    (h : Function.Injective x) : Function.Injective u := by
  intro i j hij
  have hs := simple _ (reduced_root hl hx hu j)
  rw [←form_mod hl] at hs
  have he := hu i
  rw [hij] at he
  exact h (Reduces.distinct (IsFractionRing.injective _ _) he (hu j) (hx i) (hx j) hs)

end Simplicity

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
