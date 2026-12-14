module

public import ThreeBody.SpaceNewtonDecodeSlope

/-! # Propagate polynomial enclosure and observation errors through one two-reading comparison -/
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

def observed (i j : Index) (u v : ℚ) : ℚ :=
  (quad j * u - quad i * v) * Seven.base

/-- Error for the half multiplier, including the tabulation error. -/
noncomputable def allowance (η : ℝ) : ℝ := 33/10^20 + 37506000 * η

lemma link (l : Coeff) : ev l x = Seven.evalTail x l := by
  induction l with
  | nil => rfl
  | cons h l ih => rw [ev,Seven.evalTail,ih]

lemma one_sensor (he : Seven.Within x τ d₀)
    (hu : |(a₀:ℝ) - reading τ d₀ i₀| ≤ η) :
    |(a₀:ℝ)*Seven.base - ev (coefficients i₀) x| ≤
      ((pickOutput i₀).radius:ℝ) + η * Seven.base := by
  have hw := Seven.Output.error_bound (covered he i₀)
  rw [coefficients,ev,link]
  rw [add_comm _ (η*Seven.base)]
  refine (abs_sub_le _ (reading τ d₀ i₀ * Seven.base) _).trans (add_le_add ?_ hw)
  rw [←sub_mul,abs_mul,abs_of_pos Seven.base_pos]
  exact mul_le_mul_of_nonneg_right hu Seven.base_pos.le

lemma raw_error (he : Seven.Within x τ d₀)
    (hu : |(a₀:ℝ) - reading τ d₀ i₀| ≤ η)
    (hv : |(b₀:ℝ) - reading τ d₀ j₀| ≤ η) :
    |(observed i₀ j₀ a₀ b₀:ℝ) - ev (combo i₀ j₀) x| ≤
      (budget i₀ j₀:ℝ) + (multiplier i₀ j₀:ℝ) * η := by
  have h₁ := mul_le_mul_of_nonneg_left (one_sensor he hu) (abs_nonneg (quad j₀:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (one_sensor he hv) (abs_nonneg (quad i₀:ℝ))
  rw [←abs_mul] at h₁ h₂
  have h := (abs_sub _ _).trans (add_le_add h₁ h₂)
  simp only [observed,Rat.cast_mul,Rat.cast_sub,Rat.cast_intCast,combo,minus_ev,times_ev,
    budget,multiplier,Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_natCast]
  convert h using 1
  · congr 1; ring
  ring

theorem allowance_ok (hij : i₀ ≠ j₀) (hη : 0 ≤ η) :
    (budget i₀ j₀:ℝ) + (multiplier i₀ j₀:ℝ) * η ≤
      (gain (combo i₀ j₀):ℝ) * allowance η := by
  have hh := all_pairs i₀ j₀ hij
  have ha : (budget i₀ j₀:ℝ)*10^20 ≤ 33*(gain (combo i₀ j₀):ℝ) := by exact_mod_cast hh.2.1
  have hb : (multiplier i₀ j₀:ℝ) ≤ 37506000*(gain (combo i₀ j₀):ℝ) := by exact_mod_cast hh.2.2
  unfold allowance
  linarith only [ha,mul_le_mul_of_nonneg_right hb hη]

theorem pair_error (hij : i₀ ≠ j₀) (he : Seven.Within x τ d₀)
    (hu : |(a₀:ℝ) - reading τ d₀ i₀| ≤ η)
    (hv : |(b₀:ℝ) - reading τ d₀ j₀| ≤ η) :
    |(observed i₀ j₀ a₀ b₀:ℝ) - ev (combo i₀ j₀) x| ≤
      (gain (combo i₀ j₀):ℝ) * allowance η :=
  (raw_error he hu hv).trans (allowance_ok hij ((abs_nonneg _).trans hu))

end Ribbon.Recover

end Newton

end ThreeBody.Space
