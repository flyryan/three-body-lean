module

public import ThreeBody.SpatialAllRowsLeast

/-! # Mass estimation from a noisy size graph on a short time window -/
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

variable {q₁ q₂ y : ℝ → ℝ} {R₀ δ ε κ α₁ α₂ : ℝ}

/-- The same error allowance applies everywhere in the closed time window. -/
def Within (p y : ℝ → ℝ) (t δ κ : ℝ) : Prop :=
  ∀ s : ℝ, |s-t| ≤ δ → |y s-p s| ≤ κ*δ^8

/-- A decision rule sees the measured function. Its output estimates
one scalar property of two known candidate signals. -/
def Recover (q₁ q₂ : ℝ → ℝ) (t δ κ α₁ α₂ ε : ℝ) : Prop :=
  ∃ guess : (ℝ → ℝ) → ℝ, ∀ y,
    (Within q₁ y t δ κ → |guess y-α₁| ≤ ε) ∧
    (Within q₂ y t δ κ → |guess y-α₂| ≤ ε)

lemma overlap (h : ∀ s : ℝ, |s-t| ≤ δ → |q₁ s-q₂ s| ≤ 2*κ*δ^8) :
    ∃ y, Within q₁ y t δ κ ∧ Within q₂ y t δ κ := by
  refine ⟨fun s => (q₁ s+q₂ s)/2,?_,?_⟩
  all_goals
    intro s hs
    have hu := abs_le.mp (h s hs)
    rw [abs_le]
    constructor <;> linarith

lemma common (h : ∃ y, Within q₁ y t δ κ ∧ Within q₂ y t δ κ) :
    Recover q₁ q₂ t δ κ α₁ α₂ ε ↔ |α₁-α₂| ≤ 2*ε := by
  constructor
  · obtain ⟨u,h₁,h₂⟩ := h
    rintro ⟨v,hv⟩
    have ha := abs_le.mp ((hv u).1 h₁)
    have hb := abs_le.mp ((hv u).2 h₂)
    rw [abs_le]
    constructor <;> linarith
  intro ha
  refine ⟨fun _ => (α₁+α₂)/2,fun _ => ⟨fun _ => ?_,fun _ => ?_⟩⟩
  all_goals
    rw [abs_le] at ha ⊢
    constructor <;> linarith

/-- When the two endpoint predictions are far enough apart, even one
reading at the right endpoint distinguishes them. -/
theorem single (h : 2*κ*δ^8 < |q₁ (t+δ)-q₂ (t+δ)|) (hd : 0 ≤ δ) :
    ∃ guess : ℝ → ℝ, ∀ y,
      (Within q₁ y t δ κ → guess (y (t+δ))=α₁) ∧
      (Within q₂ y t δ κ → guess (y (t+δ))=α₂) := by
  classical
  refine ⟨fun z => if |z-q₁ (t+δ)| ≤ κ*δ^8 then α₁ else α₂,fun v => ?_⟩
  have hδ : |t+δ-t| ≤ δ := by rw [add_sub_cancel_left,abs_of_nonneg hd]
  refine ⟨fun hv => ite_eq_left (hv _ hδ),fun hv => ite_eq_right (fun hg => ?_)⟩
  have ha := abs_le.mp hg
  have hb := abs_le.mp (hv _ hδ)
  rw [lt_abs] at h
  rcases h with h|h <;> linarith

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
