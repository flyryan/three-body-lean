module

public import ThreeBody.SpaceFlyoutCoulombReadingError

/-! # Stability of a cubed residual under an error of smaller order -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

variable {σ y₀ r₀ p₁ p₂ : ℝ → ℝ} {K H₀ : ℝ}

def Scaled (p : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun t => p t^3/t^4) atTop (𝓝 a)

lemma zero_cube (h : Tendsto (fun t => p t^3) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h (ε^3) (by positivity)] with t ht
  rw [Real.dist_eq,sub_zero,abs_pow] at ht
  rw [Real.dist_eq,sub_zero]
  exact lt_of_not_ge fun h' => ht.not_ge (pow_le_pow_left₀ hε.le h' 3)

lemma Scaled.cross (h₀ : Scaled p a) (h₁ : Scaled p₁ b) (he : a = 0 ∨ b = 0) :
    Tendsto (fun t => p t^2*p₁ t/t^4) atTop (𝓝 0) := by
  unfold Scaled at h₀ h₁
  have hh := (h₀.pow 2).mul h₁
  have hz : a^2*b = 0 := by rcases he with rfl|rfl <;> simp
  rw [hz] at hh
  apply zero_cube
  exact hh.congr fun _ => by ring

lemma Scaled.add_small (h₀ : Scaled p a) (h₁ : Scaled p₁ 0) :
    Scaled (fun t => p t+p₁ t) a := by
  have h₂ := (h₀.cross h₁ (Or.inr rfl)).const_mul 3
  have h₃ := (h₁.cross h₀ (Or.inl rfl)).const_mul 3
  unfold Scaled at h₀ h₁
  have hh := ((h₀.add h₂).add h₃).add h₁
  simp only [mul_zero,add_zero] at hh
  exact hh.congr fun _ => by ring

lemma Scaled.tiny (h : ∃ b ≥ 0, ∀ᶠ t in atTop, |p t| ≤ b*t) : Scaled p 0 := by
  obtain ⟨b,hb,h⟩ := h
  apply squeeze_zero_norm' _ ((tendsto_id (α:=ℝ)).const_div_atTop (b^3))
  filter_upwards [eventually_gt_atTop (0:ℝ),h] with t hp ht
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (pow_pos hp 4)]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 3)
    (by positivity : 0 ≤ t^4)).trans ?_
  exact le_of_eq (by rw [id];field_simp)

end Inertia

end Tidal.LongRange

end ThreeBody.Space
