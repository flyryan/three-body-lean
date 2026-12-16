module

public import ThreeBody.SpatialTwoDozenBundle

/-! # Prescribing any common positive time to first collision -/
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

variable {f₀ : Label → Trial t} {u₀ : ℝ} {Y₀ Y₁ : Trial s}

lemma changed (hu : 0<u₀) (ha : Y₀.energy=u₀^2*X.energy)
    (hb : Y₁.energy=u₀^2*Y.energy)
    (hc : Parameters.signal Y₀=Similarity.change u₀ (Parameters.signal X))
    (hd : Parameters.signal Y₁=Similarity.change u₀ (Parameters.signal Y))
    (h : mark Y₀=mark Y₁) : mark X=mark Y := by
  have hw (k : ℕ) := (Similarity.positive hu k).ne'
  simp only [mark,ha,hb,hc,hd,Similarity.change,Prod.mk.injEq,
    mul_right_inj' (pow_pos hu 2).ne',mul_right_inj' (hw _)] at h ⊢
  exact h

theorem Bundle.wait (h : Bundle M f₀) (hs : 0<s) : ∃ g : Label → Trial s, Bundle M g := by
  obtain ⟨l,hl,ht⟩ := Similarity.scale_exists hs
    (h.conditions (0,false,false,false)).2.2.1
  choose g hg hg' he _ hv using fun k => Similarity.adjust hl hs ht (h.conditions k)
  refine ⟨g,fun k => (hg' k).trans (h.mass k),hg,fun k => ?_,?_,?_⟩
  · rw [he]
    exact mul_pos (pow_pos hl _) (h.positive k)
  · intro j k n hn
    rw [hv,hv,Similarity.change,Similarity.change,h.common j k n hn]
  exact fun j k hj => h.apart (changed hl (he j) (he k) (hv j) (hv k) hj)

/-- Works for every triple of pairwise distinct positive masses and any
chosen positive waiting time until first contact. -/
theorem at_date (hm : Different M) (hs : 0<s) : ∃ f : Label → Trial s, Bundle M f := by
  obtain ⟨t,f,h⟩ := (close hm).exists
  exact h.wait hs

lemma separated (h : Bundle M f₀) {j k : Label}
    (he : Weighed.same M (f₀ j) (f₀ k)) : j=k :=
  h.apart (same_mark (h.mass j) (h.mass k) (h.conditions j).2.2.2.1 he)

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
