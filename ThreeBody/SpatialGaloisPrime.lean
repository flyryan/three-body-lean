module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.Tactic.NormNum

/-! # A prime above 71 and its residue characteristic -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71

open NumberField

variable (K : Type) [Field K] [NumberField K]

lemma prime_above :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q≠⊥ ∧
      Q.under ℤ=Ideal.span {(71:ℤ)} := by
  let p := Ideal.span {(71:ℤ)}
  have hp : p.IsPrime := (Ideal.span_singleton_prime (by decide : (71:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  obtain ⟨Q,_,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal (𝓞 K))
    (by rw [Ideal.under_bot];exact bot_le)
  refine ⟨Q,hq,?_,he⟩
  intro h
  rw [h,Ideal.under_bot] at he
  exact (by decide : (71:ℤ) ≠ 0) (Ideal.span_singleton_eq_bot.mp he.symm)

variable {K} {Q : Ideal (𝓞 K)}

omit [NumberField K] in
lemma quotient_size (he : Q.under ℤ=Ideal.span {(71:ℤ)}) :
    Nat.card (ℤ ⧸ Q.under ℤ)=71 := by
  rw [he]
  exact (Nat.card_congr (Int.quotientSpanEquivZMod 71).toEquiv).trans (Nat.card_zmod _)

omit [NumberField K] in
lemma quotient_char [Q.IsPrime] (he : Q.under ℤ=Ideal.span {(71:ℤ)}) :
    CharP (𝓞 K ⧸ Q) 71 := by
  apply (CharP.charP_iff_prime_eq_zero (show Nat.Prime 71 by decide)).mpr
  have h : (71:ℤ) ∈ Q.under ℤ := by rw [he];exact Ideal.subset_span (by simp)
  change algebraMap ℤ (𝓞 K) (71:ℤ) ∈ Q at h
  have hv := (Ideal.Quotient.eq_zero_iff_mem (I:=Q)).mpr h
  norm_num at hv ⊢
  exact hv

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
