module

public import ThreeBody.SpaceNewtonDecodeSearch

/-! # One verified rational estimator from any two of the fourteen measurements -/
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

/-- Output in physical multiplier units (lambda = 2 x). A diagonal call
is a sentinel for the later outlier decoder. -/
def two (f : Index → ℚ) (i j : Index) : ℚ :=
  if i = j then 2
  else 2 * (locate (combo i j) (observed i j (f i) (f j)) 72).1

noncomputable def error (η : ℝ) : ℝ := 7/10^19 + 75012000 * η

theorem error_nonneg (hη : 0 ≤ η) : 0 ≤ error η := by unfold error; positivity

/-- Uniform for every distinct pair, both times, both distances or mixed.
No bound required for the other twelve observations. -/
theorem two_ok (hij : i₀ ≠ j₀) (hx : |x| ≤ 1) (he : Seven.Within x τ d₀)
    (hu : |(f i₀:ℝ) - reading τ d₀ i₀| ≤ η)
    (hv : |(f j₀:ℝ) - reading τ d₀ j₀| ≤ η) :
    |(two f i₀ j₀:ℝ) - 2*x| ≤ error η := by
  have hη := (abs_nonneg _).trans hu
  have hg : (0:ℝ) < gain (combo i₀ j₀) := by exact_mod_cast (all_pairs i₀ j₀ hij).1
  have hd : 0 ≤ allowance η := by unfold allowance; positivity
  obtain ⟨h₁,h₂⟩ := locate_ok hx hd hg (pair_error hij he hu hv) 72
  have hb := h₁.error
  rw [h₂,allowance] at hb
  rw [two,ite_eq_right hij,Rat.cast_mul,Rat.cast_ofNat,←mul_sub,abs_mul,abs_of_pos (by norm_num: (0:ℝ)<2),
    error]
  linarith only [hb]

end Ribbon.Recover

end Newton

end ThreeBody.Space
