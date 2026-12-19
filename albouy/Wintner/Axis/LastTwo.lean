module

public import Axis.RadialSum

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


open Finset
namespace Rest
theorem eta_injective {a b : E} (sa : Regular B a) (sb : Regular B b)
    (e : η a=η b) : a^2=b^2 := by
  have k := (div_eq_div_iff sa.nz sb.nz).mp e
  linear_combination k

theorem last_two (R : Rest ι B) (u : R.Radial) (n : R.set.card≤2)
    (a : R.m 0=0) (b : R.m 1=0) (c : R.der₀=0) :
    ∀ i∈R.set, R.a i=0 := by
  classical
  intro i hi
  by_contra bad
  unfold m at a b
  unfold der₀ at c
  rw [←add_sum_erase _ _ hi] at a b c
  simp only [pow_zero,mul_one] at a
  simp only [pow_one] at b
  have nz := mul_ne_zero (R.wn i hi) bad
  have ne : R.set.erase i ≠ ∅ := by
    intro z
    rw [z,sum_empty,add_zero] at a
    exact nz a
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (R.set.erase i).card=1 by
    have u := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    have e := card_erase_of_mem hi
    omega)
  have q := mem_erase.mp (show j ∈ R.set.erase i by simp [hj])
  rw [hj,sum_singleton] at a b c
  apply q.1
  symm
  refine R.inj u i hi j q.2 (eta_injective (R.ha i hi) (R.ha j q.2) ?_) ?_ bad
  · apply mul_left_cancel₀ nz
    linear_combination b - η (R.a j)*a
  · apply mul_left_cancel₀ (R.wn i hi)
    linear_combination R.c j*a - R.a j*c

variable [CharZero E] [IsAlgClosed E]
theorem cubic_bound (R : Rest ι B) (a : ∀ i∈R.set, R.a i=0)
    (u : R.Radial) (h : Zone v B) (l : v t<1) (w : v y≤1) :
    v (R.F v t y-t*y*R.G v t y) ≤ (v t*v y)^3 := by
  unfold F G
  rw [mul_sum]
  apply errors
  intro i hi
  have g := ((R.ha i hi).deriv h ((R.point h i hi w).trans_lt l)).left
  have eq : R.z t y i=R.c i*(t*y) := by rw [z,u i hi,a i hi]; ring
  have b : v (R.z t y i) ≤ v t*v y := by
    rw [eq];exact noAmplify (h.le (R.hc i hi)) (map_mul _ _ _).le
  have e := noAmplify (h.le (R.hw i hi)) (noAmplify' (bneg (boundedPow b 3)) g)
  convert e using 2
  unfold reg;rw [eq];ring

end Rest
end Axis
