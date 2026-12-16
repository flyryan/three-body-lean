module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Extension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Quadratic extensions with a negative conjugate -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField Module

/-- A quadratic extension of a prime degree real field in which one
new square has a negative conjugate. -/
structure Tower (K L : IntermediateField ℚ ℝ) : Prop where
  base : K ≤ L
  prime : Nat.Prime (finrank ℚ K)
  size : finrank ℚ L = finrank ℚ K * 2
  sign : ∃ (z : ℝ) (_ : z ∈ L) (y : K) (σ : K →ₐ[ℚ] ℝ),
    (y:ℝ)=z^2 ∧ σ y < 0

namespace Tower
variable {K L F : IntermediateField ℚ ℝ}

lemma finite (h : Tower K L) : FiniteDimensional ℚ L :=
  finite_of_finrank_pos (h.size.symm ▸ Nat.mul_pos h.prime.pos (by decide : 0<2))

lemma segment (h : Tower K L) (a : K ≤ F) (b : F ≤ L) : F=K ∨ F=L := by
  have : FiniteDimensional ℚ L := h.finite
  have : FiniteDimensional ℚ F :=
    FiniteDimensional.of_injective (IntermediateField.inclusion b).toLinearMap
      (IntermediateField.inclusion b).injective
  obtain ⟨n,hn⟩ := finrank_dvd_of_le_right a
  have hd := finrank_dvd_of_le_right b
  rw [hn,h.size] at hd
  have hv := (Nat.dvd_prime Nat.prime_two).mp ((mul_dvd_mul_iff_left h.prime.ne_zero).mp hd)
  rcases hv with he|he
  · left
    exact (eq_of_le_of_finrank_eq a (by rw [hn,he,mul_one])).symm
  right
  exact eq_of_le_of_finrank_eq b (by rw [hn,he,h.size])

/-- No embedding realizing the negative conjugate can extend across
a generator of the upper field with entirely real conjugates. -/
lemma trapped (h : Tower K L) {x : ℝ} (hx : x ∈ L)
    (hs : ((minpoly ℚ x).map (algebraMap ℚ ℝ)).Splits) : x ∈ K := by
  have : FiniteDimensional ℚ L := h.finite
  have hi : IsIntegral ℚ x :=
    ((IsAlgebraic.of_finite ℚ (⟨x,hx⟩ : L)).algHom L.val).isIntegral
  obtain ⟨z,hz,y,σ,hy,hneg⟩ := h.sign
  let a : Lifts ℚ ℝ ℝ := ⟨K,σ⟩
  obtain ⟨b,hab,hb⟩ := a.exists_lift_of_splits hi hs
  obtain ⟨j,hj⟩ := Lifts.le_iff.mp hab
  rcases h.segment (F:=L ⊓ b.carrier) (le_inf h.base j) inf_le_left with he|he
  · exact he ▸ (show x ∈ L ⊓ b.carrier from ⟨hx,hb⟩)
  have hl : L ≤ b.carrier := he ▸ (inf_le_right : L ⊓ b.carrier ≤ b.carrier)
  let w : b.carrier := ⟨z, hl hz⟩
  have hw : IntermediateField.inclusion j y = w^2 := Subtype.ext hy
  change a.emb y < 0 at hneg
  rw [←hj,AlgHom.comp_apply,hw,map_pow] at hneg
  exact ((sq_nonneg _).not_gt hneg).elim

end Tower
end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
