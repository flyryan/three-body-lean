module

public import ThreeBody.SpatialShortMargin
public import ThreeBody.SpatialHiddenEnergyBound

/-! # The best universal power is the least exact comparison order divided by three -/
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

open Measurement
namespace Resolve

variable {X Y : Trial t} {m : ℕ}

def Separates (m : ℕ) : Prop :=
  ∀ {t : ℝ} (X : Trial t), X.hit → ∃ c : ℝ, 0<c ∧ Margin X m c

lemma vanish (h : X.agrees Y m) :
    Tendsto (fun s => |X.size s-Y.size s|/|s-t|^((m:ℝ)/3)) (𝓝[≠] t) (𝓝 0) := by
  have he := (term_jet _ _ _ _ _).mp h
  have ha : AnalyticAt ℝ (chart X.size t) 0 :=
    analytic_chart X.valid (regular_launch X.valid) X.inside
  have hb : AnalyticAt ℝ (chart Y.size t) 0 :=
    analytic_chart Y.valid (regular_launch Y.valid) Y.inside
  simpa only [abs_zero] using first_term (q₁:=X.size) (q₂:=Y.size) ha hb
    (n:=m) (c:=0) (fun i hi => he i hi.le) (sub_eq_zero.mpr (he m le_rfl))

lemma necessary (h : Separates m) : Controls (max 16 m) := by
  intro t X Y hx
  refine ⟨fun ha => ?_,fun hh => (chart_record hh X.valid X.inside _).2⟩
  obtain ⟨c,hc,hm⟩ := h X hx
  obtain ⟨s,⟨_,hh⟩,hv,hs⟩ := (hm.and
    (((vanish (ha.mono (le_max_right _ _))).eventually (gt_mem_nhds hc)).and
      self_mem_nhdsWithin)).exists
  have hp := abs_pos.mpr (sub_ne_zero.mpr (show s≠t from hs))
  exact (hh ⟨X,X.refl _⟩ ⟨Y,ha.mono (le_max_left _ _)⟩).mp
    ((div_lt_iff₀ (Real.rpow_pos_of_pos hp _)).mp hv).le

/-- The least integer exponent index for a guaranteed margin is exactly
the least order that decides complete graph equality at a contact. -/
theorem iff_controls : Separates m ↔ Controls m := by
  refine ⟨fun hs => ?_,fun hc => fun _ hx => margin hc hx⟩
  have hn : Controls (max 16 m) := necessary hs
  have hm := Hidden.lower hn
  rwa [max_eq_right (by omega : 16≤m)] at hn

theorem optimal :
    ∃ k : ℕ, 26 ≤ k ∧ (∀ m, Controls m ↔ k≤m) ∧ (∀ m, Separates m ↔ k≤m) := by
  obtain ⟨k,_,hk,_,hh,_⟩ := Hidden.least_orders
  exact ⟨k,hk,hh,fun m => iff_controls.trans (hh m)⟩

/-- One actual reading at any sufficiently near time, with pointwise
error less than or equal to half the margin. It suffices to compare the
proposed predictions with the observed number. -/
theorem noisy (h : Margin X m c) :
    ∀ᶠ s in 𝓝[≠] t, ∀ (z : ℝ) (Y Z : Compatible X),
      |graph X Y s-z| ≤ c/2*|s-t|^((m:ℝ)/3) →
      |graph X Z s-z| ≤ c/2*|s-t|^((m:ℝ)/3) → Same Y.val Z.val := by
  filter_upwards [h] with s hs
  intro z Y Z h₁ h₂
  apply (hs.2 Y Z).mp
  rw [abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

end Resolve
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
