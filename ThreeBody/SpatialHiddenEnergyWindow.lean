module

public import ThreeBody.SpatialHiddenEnergyEstimate

/-! # Distinguishing two size histories at an arbitrary power of the window radius -/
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


namespace Measurement
variable {q₁ q₂ : ℝ → ℝ} {ρ κ : ℝ}

/-- The true size at each date is known only to a stated absolute error. -/
def Near (p y : ℝ → ℝ) (t δ κ ρ : ℝ) : Prop :=
  Accepts {s | |s-t| ≤ δ} (fun _ => κ*δ^ρ) p y

/-- Even the whole observed function could come from either motion. -/
def Tie (q₁ q₂ : ℝ → ℝ) (t κ ρ : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ y, Near q₁ y t δ κ ρ ∧ Near q₂ y t δ κ ρ

/-- The right endpoint alone distinguishes them for every admissible error. -/
def Clear (q₁ q₂ : ℝ → ℝ) (t κ ρ : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ test : ℝ → Prop, ∀ y,
    (Near q₁ y t δ κ ρ → test (y (t+δ))) ∧
    (Near q₂ y t δ κ ρ → ¬test (y (t+δ)))

lemma incompatible (ht : Tie q₁ q₂ t κ ρ) (hc : Clear q₁ q₂ t κ ρ) : False := by
  obtain ⟨_,⟨y,h₁,h₂⟩,test,h⟩ := (ht.and hc).exists
  exact (h y).2 h₂ ((h y).1 h₁)

lemma near (he : q₁ t=q₂ t) (hρ : 0 ≤ ρ) (hk : 0 ≤ κ)
    (hh : ∀ᶠ s in 𝓝[≠] t, |q₁ s-q₂ s|/|s-t|^ρ ≤ 2*κ) :
    Tie q₁ q₂ t κ ρ := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhdsWithin_iff.mp hh
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  have hδ₀ : 0<δ := hδ.1
  apply shared.mpr
  intro s hs
  change |s-t| ≤ δ at hs
  rw [←mul_assoc]
  by_cases ha : s=t
  · rw [ha,he,sub_self,abs_zero]
    positivity
  have hm : s∈Metric.ball t d := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact lt_of_le_of_lt hs hδ.2
  have hu : |q₁ s-q₂ s|/|s-t|^ρ ≤ 2*κ := h ⟨hm,ha⟩
  have hp := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ha)) ρ
  exact ((div_le_iff₀ hp).mp hu).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hs hρ) (by positivity))

lemma far (hh : ∀ᶠ s in 𝓝[≠] t, 2*κ < |q₁ s-q₂ s|/|s-t|^ρ) :
    Clear q₁ q₂ t κ ρ := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhdsWithin_iff.mp hh
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  have hδ₀ : 0<δ := hδ.1
  have hm : t+δ∈Metric.ball t d := by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ₀]
    exact hδ.2
  have ha : t+δ≠t := (lt_add_of_pos_right t hδ₀).ne'
  have hu : 2*κ < |q₁ (t+δ)-q₂ (t+δ)|/|t+δ-t|^ρ := h ⟨hm,ha⟩
  rw [add_sub_cancel_left,abs_of_pos hδ₀,lt_div_iff₀ (Real.rpow_pos_of_pos hδ₀ _)] at hu
  have hm' : |t+δ-t| ≤ δ := by rw [add_sub_cancel_left,abs_of_pos hδ₀]
  refine ⟨fun z => |z-q₁ (t+δ)| ≤ κ*δ^ρ,fun y => ⟨fun hv => hv _ hm',fun hv hg => ?_⟩⟩
  have h₁ := abs_le.mp hg
  have h₂ : |y (t+δ)-q₂ (t+δ)| ≤ κ*δ^ρ := hv _ hm'
  rw [abs_le] at h₂
  rw [lt_abs] at hu
  rcases hu with hu|hu <;> linarith

end Measurement

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
