module

public import ThreeBody.SpatialAnalyticWindowBounds

/-! # A common convergence radius on part of every open parameter region -/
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


namespace Window
open scoped ENNReal NNReal
open Parameters
variable {a₀ : Params} {U₀ : Set Params} {C₀ : ℝ} {ρ : ℝ≥0}

variable {Z : Type*} [TopologicalSpace Z] [BaireSpace Z] {W : Set Z}

/-- Pointwise convergence of Taylor series, with continuous
coefficients, supplies a common bound somewhere inside every open patch.
No continuity assumption on the radius function is needed. -/
theorem common (J : Z → ℕ → ℝ) (ho : IsOpen W) (he : W.Nonempty)
    (hc : ∀ n, ContinuousOn (fun x => J x n) W)
    (ha : ∀ x∈W, ∃ p : ℝ → ℝ, AnalyticAt ℝ p 0 ∧ J x=term p) :
    ∃ W' : Set Z, IsOpen W' ∧ W'.Nonempty ∧ W'⊆W ∧
      ∃ (ρ : ℝ≥0) (C : ℝ), 0<ρ ∧ ∀ x∈W', Bounded (J x) ρ C := by
  let : BaireSpace W := ho.baireSpace
  let : Nonempty W := he.to_subtype
  let cells := fun mk : ℕ × ℕ => {x : W | Bounded (J x.val) (shrink mk.1) mk.2}
  have hclosed : ∀ mk, IsClosed (cells mk) := by
    intro mk
    simp only [cells,Bounded,ofPred_forall]
    apply isClosed_iInter
    intro n
    exact isClosed_le ((continuousOn_iff_continuous_domRestrict.mp (hc n)).norm.mul
      continuous_const) continuous_const
  have hcover : ⋃ mk, cells mk=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨p,hp,hx⟩ := ha x x.property
    obtain ⟨m,k,h⟩ := bounded hp
    refine mem_iUnion.mpr ⟨(m,k),?_⟩
    change Bounded (J x) (shrink m) k
    rwa [hx]
  obtain ⟨mk,hh⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  refine ⟨Subtype.val '' interior (cells mk),ho.isOpenMap_subtype_val _ isOpen_interior,
    hh.image _,?_,shrink mk.1,mk.2,shrink_pos _,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  rintro _ ⟨x,hx,rfl⟩
  exact interior_subset hx

end Window
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
