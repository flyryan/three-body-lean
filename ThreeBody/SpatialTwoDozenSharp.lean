module

public import ThreeBody.SpatialTwoDozenWait

/-! # Sharp twenty-four-orbit ambiguity for the fixed six readings -/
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


namespace Many
open Weighed
variable {j : Data} {X Y : Trial t} {B H D₀ V₀ x₀ y₀ a₀ ε : ℝ}
variable {h₁ h₂ h₃ : Bool}

variable {f₀ : Label → Trial t}

lemma Bundle.fits (h : Bundle M f₀) (j k : Label) : Weighed.fits empty (f₀ j) (f₀ k) :=
  ⟨(h.mass k).trans (h.mass j).symm,
    ⟨(h.conditions k).2.2.2.1,by simp [empty,Prior.holds]⟩,h.common j k⟩

lemma Bundle.lower (h : Bundle M f₀) (j : Label) (hc : covered (f₀ j) empty n) : 24≤n := by
  classical
  obtain ⟨S,hs,ha,hb⟩ := hc
  have hw (k : Label) : ∃ i : ↥S, Weighed.same (f₀ j).mass i.val (f₀ k) := by
    obtain ⟨Y,hY,he⟩ := hb _ (h.fits j k)
    exact ⟨⟨Y,hY⟩,he⟩
  choose m hm using hw
  have he (k : Label) : mark (m k).val=mark (f₀ k) := by
    have hh := ha (m k).val (m k).property
    exact same_mark hh.1 (h.fits j k).1 hh.2.1.1 (hm k)
  have hi : Function.Injective m := by
    intro a b hab
    exact h.apart (by change mark (f₀ a)=mark (f₀ b);rw [←he,←he,hab])
  have hx := Fintype.card_le_of_injective m hi
  simp only [Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe] at hx
  exact le_trans hx hs

/-- The exact ambiguity of this schedule at each of its alternatives.
No finite set of fewer than 24 representative orbits will do. -/
theorem sharp (hm : Different M) (hs : 0<s) :
    ∃ f : Label → Trial s, Bundle M f ∧
      (∀ j k, Weighed.same M (f j) (f k) → j=k) ∧
      ∀ j, IsLeast {n | covered (f j) ⟨none,none⟩ n} 24 := by
  obtain ⟨f,h⟩ := at_date hm hs
  refine ⟨f,h,fun _ _ => separated h,fun j => ⟨?_,fun _ hn => h.lower j hn⟩⟩
  exact Weighed.six (h.conditions j).2.2.2.1

/-- Uniform bound for the given six readings at a specified date.
Competing orbits have the same masses and G. -/
theorem uniform (hm : Different M) (hs : 0<s) :
    IsLeast {n | ∀ X : Trial s, X.mass=M → X.hit → covered X ⟨none,none⟩ n} 24 := by
  refine ⟨fun _ _ h => Weighed.six h,?_⟩
  intro n hn
  obtain ⟨_,h⟩ := at_date hm hs
  let j : Label := (0,false,false,false)
  exact h.lower j (hn _ (h.mass j) (h.conditions j).2.2.2.1)

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
