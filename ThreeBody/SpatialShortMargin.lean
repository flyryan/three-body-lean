module

public import ThreeBody.SpatialShortGroups

/-! # A single additional reading after the exact order-16 record -/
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

variable {X Y Z Y₁ Z₁ : Trial t} {m : ℕ}

abbrev Compatible (X : Trial t) := {Y : Trial t // X.agrees Y 16}
def graph (X : Trial t) (i : Compatible X) := i.val.size

lemma transfer (ha : Y₁.same Y) (hb : Z₁.same Z) (h : Same Y₁ Z₁) : Same Y Z := by
  apply complete
  intro n
  exact (ha.all_orders n).symm.trans
    ((show Y₁.agrees Z₁ n from (chart_record h Y₁.valid Y₁.inside n).2).trans (hb.all_orders n))

lemma at_sample (h : Y₁.same Y) (hs : s∈Y₁.life) :
    s∈Y.life ∧ Y₁.size s=Y.size s := by
  have hh := complete h.all_orders
  exact ⟨hh.lifetime ▸ hs,hh.size hs⟩

/-- An exact order-16 collision record plus a single nearby noisy
measurement determines the complete size history, with a positive
pairwise margin that works for all compatible motions simultaneously. -/
def Margin (X : Trial t) (m : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[≠] t, (∀ Y : Compatible X, s∈Y.val.life) ∧
    ∀ Y Z : Compatible X,
      |graph X Y s-graph X Z s| ≤ c*|s-t|^((m:ℝ)/3) ↔ Same Y.val Z.val

theorem margin (hm : Controls m) (hX : X.hit) :
    ∃ c : ℝ, 0<c ∧ Margin X m c := by
  obtain ⟨S,_,hs,hw⟩ := Counts.all_contacts hX
  have hp (i j : ↥S) : i.val.size t=j.val.size t :=
    (center (hs _ i.property)).symm.trans (center (hs _ j.property))
  obtain ⟨z,hz,_⟩ := hw X (X.refl _)
  have : Nonempty ↥S := ⟨⟨z,hz⟩⟩
  obtain ⟨c,hc,he⟩ := group hm (fun i : ↥S => i.val)
    (fun i => (hs _ i.property).hit (by decide) hX) hp
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with s ha
  have hl (Y : Compatible X) : s∈Y.val.life := by
    obtain ⟨y,hy,h⟩ := hw _ Y.property
    exact (at_sample h (ha.1 ⟨y,hy⟩)).1
  refine ⟨hl,?_⟩
  intro Y Z
  constructor
  · intro hgap
    obtain ⟨y,hy,h₁⟩ := hw _ Y.property
    obtain ⟨w,hw,h₂⟩ := hw _ Z.property
    apply transfer h₁ h₂ (ha.2 ⟨y,hy⟩ ⟨w,hw⟩ ?_)
    change |y.size s-w.size s| ≤ _
    rw [(at_sample h₁ (ha.1 ⟨y,hy⟩)).2,(at_sample h₂ (ha.1 ⟨w,hw⟩)).2]
    exact hgap
  intro ha
  have h₁ : graph X Y s=graph X Z s := ha.size (hl Y)
  rw [h₁,sub_self,abs_zero]
  exact mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _)

theorem one_extra :
    ∃ m : ℕ, ∀ {t : ℝ} (X : Trial t), X.hit → ∃ c : ℝ, 0<c ∧ Margin X m c := by
  obtain ⟨m,hm⟩ := bound
  exact ⟨m,fun _ h => margin hm h⟩

end Resolve
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
