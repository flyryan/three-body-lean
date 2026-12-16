module

public import ThreeBody.SpatialInfiniteCrowd

/-! # Sixteen is the least possible order for universal finiteness -/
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

namespace Continuum

variable {I₀ d₀ H₀ j₀ : ℝ} {L : E} {X : ℝ → Trial t}

/-- On the very same physical solution, the record abruptly changes
from allowing a continuum to allowing only finitely many orbits. -/
theorem Crowd.boundary (h : Crowd M I₀ d₀ H₀ L X) (r : ℝ) :
    Counts.Covered (X r) 16 120 ∧ ∀ n≤15, ∀ k, ¬Counts.Covered (X r) n k := by
  have hx : (X r).hit := (labels_split _ _).mpr (Or.inl (h.physical r).pair)
  exact ⟨Counts.all_contacts hx,fun _ hn k => h.no_finite hn r k⟩

/-- One common bound is required across all binary contacts, with
neither masses nor conserved quantities as extra input. -/
def UniformFinite (n : ℕ) : Prop :=
  ∃ k : ℕ, ∀ {t : ℝ} (X : Trial t), X.hit → Counts.Covered X n k

/-- A weaker requirement lets the finite bound depend on the entire
realized orbit. The least observation order is unchanged. -/
def PointwiseFinite (n : ℕ) : Prop :=
  ∀ {t : ℝ} (X : Trial t), X.hit → ∃ k, Counts.Covered X n k

lemma threshold (h : PointwiseFinite n) : 16≤n := by
  by_contra! he
  obtain ⟨_,X,hX⟩ :=
    (continuum Example.system rfl (one_pos : (0:ℝ)<1) (one_pos : (0:ℝ)<1) 0 0).exists
  have hx : (X 0).hit := (labels_split _ _).mpr (Or.inl (hX.physical 0).pair)
  obtain ⟨k,hk⟩ := h _ hx
  exact hX.no_finite (by omega : n≤15) 0 k hk

theorem least_order :
    IsLeast {n | UniformFinite n} 16 ∧ IsLeast {n | PointwiseFinite n} 16 := by
  refine ⟨⟨⟨120,fun _ hx => Counts.all_contacts hx⟩,?_⟩,
    ⟨fun _ hx => ⟨120,Counts.all_contacts hx⟩,fun _ h => threshold h⟩⟩
  rintro _ ⟨k,h⟩
  exact threshold (fun X hx => ⟨k,h X hx⟩)

end Continuum
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
