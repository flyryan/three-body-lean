module

public import ThreeBody.SpaceNewtonDecodeRank

/-! # A deterministic estimator robust to six arbitrary corrupted or missing readings -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

/-- Neither the unknown velocity multiplier nor the identity of the good
measurements is supplied to the algorithm. -/
def decode (f : Index → ℚ) : ℚ := select (fun i => select (two f i))

variable {s₀ : Finset Index}
variable (hx : |x| ≤ 1) (he : Seven.Within x τ d₀)
    (hs : 8 ≤ s₀.card) (hh : ∀ i ∈ s₀, |(f i:ℝ) - reading τ d₀ i| ≤ η)
include hx he hs hh

/-- A good slot has at least seven other good partners. Its diagonal
entry at 2 supplies the eighth lower estimate. -/
theorem row_estimate (hi : i₀ ∈ s₀) :
    |(select (two f i₀):ℝ) - 2*x| ≤ error η := by
  have hη := (abs_nonneg _).trans (hh _ hi)
  have hu : 2*x - error η ≤ 2 := by linarith only [(abs_le.mp hx).2,error_nonneg hη]
  rw [select_eq,abs_le]
  constructor
  · suffices hh' : 2*x - error η ≤ (seventh (two f i₀):ℝ) by linarith only [hh']
    refine lower_seventh hu hs ?_
    intro j hj
    by_cases hij : i₀ = j
    · subst j; simpa [two] using hu
    have h := two_ok hij hx he (hh _ hi) (hh _ hj)
    linarith only [(abs_le.mp h).1]
  rw [sub_le_iff_le_add]
  have hc : 7 ≤ (s₀.erase i₀).card := by rw [Finset.card_erase_of_mem hi]; omega
  refine upper_seventh hc ?_
  intro j hj
  obtain ⟨hij,hj'⟩ := Finset.mem_erase.mp hj
  exact sub_le_iff_le_add.mp (abs_le.mp (two_ok hij.symm hx he (hh _ hi) (hh _ hj'))).2

theorem decode_ok :
    |(decode f:ℝ) - 2*x| ≤ 7/10^19 + 75012000 * η := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s₀.card by omega)
  have hη := (abs_nonneg _).trans (hh _ hi)
  have hu : 2*x - error η ≤ 2 := by linarith only [(abs_le.mp hx).2,error_nonneg hη]
  change |(decode f:ℝ) - 2*x| ≤ error η
  rw [decode,select_eq,abs_le]
  constructor
  · have h := lower_seventh (f:=fun i => select (two f i)) hu hs (by
      intro j hj
      have he' := row_estimate hx he hs hh hj
      linarith only [(abs_le.mp he').1])
    linarith only [h]
  rw [sub_le_iff_le_add]
  exact upper_seventh (le_trans (by decide : 7 ≤ 8) hs) fun j hj =>
    sub_le_iff_le_add.mp (abs_le.mp (row_estimate hx he hs hh hj)).2

end Ribbon.Recover

end Newton

end ThreeBody.Space
