import FreedomQuotient

/-! The fibre over the fraction field of the position coordinates.
Its height is exactly the difference of the two Cartesian heights. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev FieldAt (P : Ideal Cartesian) := FractionRing (reduced P)
abbrev fibreIn (P : Ideal Cartesian) := algebraMap (Poly (reduced P)) (Poly (FieldAt P))
def fibre (P : Ideal Cartesian) := (P.map (reduceBy P)).map (fibreIn P)
abbrev denominators (P : Ideal Cartesian) := Submonoid.map (C (σ:=Idx)) (reduced P)⁰

variable {P : Ideal Cartesian}

theorem prime (p : P.IsPrime) : (fibre P).IsPrime := by
  have := base_prime p
  exact IsLocalization.isPrime_of_isPrime_disjoint (denominators P)
    (Poly (FieldAt P)) _ (reduced_prime p) (disjoint p)

theorem exact_height (p : P.IsPrime) :
    P.height=(base P).height+(fibre P).height := by
  have := base_prime p
  have := reduced_prime p
  have h := IsLocalization.height_map_of_disjoint (R:=Poly (reduced P)) (S:=Poly (FieldAt P))
    (denominators P) (P.map (reduceBy P)) (disjoint p)
  exact (quotient_height p).trans (congrArg ((base P).height + ·) h.symm)

lemma dim_six (K : Type) [Field K] : ringKrullDim (Poly K)=6 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  simp [Idx]

lemma at_most (p : P.IsPrime) : (fibre P).height≤6 := by
  have := base_prime p
  have := prime p
  have k := Ideal.height_le_ringKrullDim_of_isPrime (I:=fibre P)
  rw [dim_six] at k
  exact WithBot.coe_le_coe.mp k

theorem upper (p : P.IsPrime) : P.height≤(base P).height+6 := by
  rw [exact_height p]
  exact add_le_add_right (at_most p) _

lemma maximal (p : P.IsPrime) (w : (base P).height+6≤P.height) : (fibre P).IsMaximal := by
  have := base_prime p
  have := prime p
  have d := dim_six (FieldAt P)
  let : FiniteRingKrullDim (Poly (FieldAt P)) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top,d]
    norm_num
    intro z
    exact (show (6:ℕ∞)≠⊤ by simp) (WithBot.coe_injective z)
  rw [exact_height p] at w
  have h := (ENat.add_le_add_iff_left (Ideal.height_ne_top (base_prime p).ne_top)).mp w
  exact Ideal.isMaximal_of_height_eq_ringKrullDim (by
    rw [d];exact WithBot.coe_injective.eq_iff.mpr (le_antisymm (at_most p) h))

end
end Three.RealPhase.Data.Freedom
