module

public import ThreeBody.SpatialLongMatchWindow

/-! # Sharp eighth-power noise threshold for a two-candidate decision -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Resolution

variable {q₁ q₂ : ℝ → ℝ} {δ ε κ α₁ α₂ : ℝ}

lemma close (he : q₁ t=q₂ t) (hκ : 0 ≤ 2*κ)
    (hh : ∀ᶠ s in 𝓝[≠] t, |(q₁ s-q₂ s)/(s-t)^8| < 2*κ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ y, Within q₁ y t δ κ ∧ Within q₂ y t δ κ := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhdsWithin_iff.mp hh
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  apply overlap
  intro s hs
  by_cases ha : s=t
  · rw [ha,he,sub_self,abs_zero]
    exact mul_nonneg hκ (by positivity)
  have hm : s∈Metric.ball t d := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact lt_of_le_of_lt hs hδ.2
  have hu : |(q₁ s-q₂ s)/(s-t)^8| < 2*κ := h ⟨hm,ha⟩
  rw [abs_div,abs_pow] at hu
  have hp := pow_pos (abs_pos.mpr (sub_ne_zero.mpr ha)) 8
  exact ((div_lt_iff₀ hp).mp hu).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 8) hκ)

lemma apart (hh : ∀ᶠ s in 𝓝[≠] t, 2*κ < |(q₁ s-q₂ s)/(s-t)^8|) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 2*κ*δ^8 < |q₁ (t+δ)-q₂ (t+δ)| := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhdsWithin_iff.mp hh
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  have hδ₀ : 0<δ := hδ.1
  have hm : t+δ∈Metric.ball t d := by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ₀]
    exact hδ.2
  have ha : t+δ≠t := (lt_add_of_pos_right t hδ₀).ne'
  have hu : 2*κ < |(q₁ (t+δ)-q₂ (t+δ))/(t+δ-t)^8| := h ⟨hm,ha⟩
  rw [add_sub_cancel_left,abs_div,abs_pow,abs_of_pos hδ₀] at hu
  exact (lt_div_iff₀ (pow_pos hδ₀ _)).mp hu

/-- Sharp threshold away from the transition value. For error above the
threshold the best possible uniform guarantee is half the parameter gap.
For smaller error a single reading at the right endpoint suffices. -/
theorem sharp (he : q₁ t=q₂ t)
    (lim : Tendsto (fun s => (q₁ s - q₂ s)/(s-t)^8) (𝓝[≠] t) (𝓝 c)) (α₁ α₂ : ℝ) :
    (∀ κ : ℝ, |c| < 2*κ → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ ε, Recover q₁ q₂ t δ κ α₁ α₂ ε ↔ |α₁-α₂| ≤ 2*ε) ∧
    (∀ κ : ℝ, 0 ≤ κ → 2*κ < |c| → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ guess : ℝ → ℝ, ∀ y,
        (Within q₁ y t δ κ → guess (y (t+δ))=α₁) ∧
        (Within q₂ y t δ κ → guess (y (t+δ))=α₂)) := by
  constructor
  · intro κ hk
    filter_upwards [close he ((abs_nonneg _).trans hk.le) (lim.abs.eventually_lt_const hk)] with δ hδ
    exact fun _ => common hδ
  intro κ _ hk
  filter_upwards [apart (lim.abs.eventually_const_lt hk),self_mem_nhdsWithin] with δ hδ hd
  exact single hδ (le_of_lt hd)

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
