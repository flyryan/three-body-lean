module

public import ThreeBody.SpatialLongMatchShare
public import ThreeBody.SpatialLongMatchRemainder

/-! # An exact classification including the equality case -/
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
variable {q₁ q₂ : ℝ → ℝ} {δ κ a₁ a₂ : ℝ} {side : Bool}

/-- At this resolution even the entire measured function can be
consistent with both candidates. -/
def Ambiguous (q₁ q₂ : ℝ → ℝ) (t κ a₁ a₂ : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), (∃ y, Within q₁ y t δ κ ∧ Within q₂ y t δ κ) ∧
    (∀ ε, Recover q₁ q₂ t δ κ a₁ a₂ ε ↔ |a₁-a₂| ≤ 2*ε) ∧
    ¬Recover q₁ q₂ t δ κ a₁ a₂ (499/2000)

/-- A single endpoint observation suffices to recover the parameter. -/
def Distinct (q₁ q₂ : ℝ → ℝ) (t κ a₁ a₂ : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ guess : ℝ → ℝ, ∀ y,
    (Within q₁ y t δ κ → guess (y (t+δ))=a₁) ∧
    (Within q₂ y t δ κ → guess (y (t+δ))=a₂)

/-- The ambiguity condition includes equality on the positive mass
contrast branch and excludes it on the negative branch. -/
def Blurred (side : Bool) (c κ : ℝ) :=
  |c| < 2*κ ∨ (|c|=2*κ ∧ side=true)

def Boundary (side : Bool) (q₁ q₂ : ℝ → ℝ) (t c a₁ a₂ : ℝ) : Prop :=
  ∀ κ, 0 ≤ κ →
    (Blurred side c κ → Ambiguous q₁ q₂ t κ a₁ a₂) ∧
    (¬Blurred side c κ → Distinct q₁ q₂ t κ a₁ a₂)

theorem boundary (he : q₁ t=q₂ t) (hgap : 499/1000 < |a₁-a₂|)
    (hs : if side then c<0 else 0<c)
    (lim : Tendsto (fun s => (q₁ s-q₂ s)/(s-t)^8) (𝓝[≠] t) (𝓝 c))
    (hu : ∀ᶠ s in 𝓝[≠] t, c < (q₁ s-q₂ s)/(s-t)^8) :
    Boundary side q₁ q₂ t c a₁ a₂ := by
  intro κ hk
  constructor
  · intro hb
    have hsmall : ∀ᶠ s in 𝓝[≠] t, |(q₁ s-q₂ s)/(s-t)^8| < 2*κ := by
      rcases hb with h|⟨h,hside⟩
      · exact lim.abs.eventually_lt_const h
      rw [ite_eq_left hside] at hs
      filter_upwards [hu,lim.eventually_lt_const hs] with s h₁ h₂
      rw [←h,abs_of_neg hs,abs_of_neg h₂]
      exact neg_lt_neg h₁
    filter_upwards [close he (by positivity : 0 ≤ 2*κ) hsmall] with δ hδ
    refine ⟨hδ,fun _ => common hδ,fun h₀ => ?_⟩
    have h₁ := (common hδ).mp h₀
    linarith only [hgap,h₁]
  intro hb
  have hbig : ∀ᶠ s in 𝓝[≠] t, 2*κ < |(q₁ s-q₂ s)/(s-t)^8| := by
    rcases (le_of_not_gt (fun h => hb (.inl h)) : 2*κ ≤ |c|).eq_or_lt with h|h
    · have hside : side≠true := fun h' => hb (.inr ⟨h.symm,h'⟩)
      rw [ite_eq_right hside] at hs
      filter_upwards [hu] with s hut
      rw [h,abs_of_pos hs]
      exact hut.trans_le (le_abs_self _)
    exact lim.abs.eventually_const_lt h
  filter_upwards [apart hbig,self_mem_nhdsWithin] with δ hδ hd
  exact single hδ (le_of_lt hd)

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
