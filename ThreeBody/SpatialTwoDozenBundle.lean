module

public import ThreeBody.SpatialTwoDozenFamily

/-! # Positive-energy, all-time alternatives with common answers -/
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

structure Bundle (M : Masses) (f : Label → Trial t) : Prop where
  mass : ∀ j, (f j).mass=M
  conditions : ∀ j, Similarity.Eligible M.G (f j)
  positive : ∀ j, 0<(f j).energy
  common : ∀ j k, empty.reads (Parameters.signal (f j)) (Parameters.signal (f k))
  apart : Function.Injective (fun j => mark (f j))

variable {u₀ : Charts M} {x₀ : Label → Trial t}

theorem bundle (hm : Different M) (h : Complete u₀ ε T) (he : 0<ε)
    (hr : ∀ k, Realizes M (point u₀ ε T k) (x₀ k)) : Bundle M x₀ := by
  refine ⟨fun k => (hr k).system,fun k => ?_,fun k => ?_,?_,?_⟩
  · have j := hr k
    exact ⟨by rw [j.system],j.global,j.first.1,j.first.2.1,j.spin,
      fun u hu => (j.first.2.2 u hu).2⟩
  · rw [(hr k).energy]
    exact (h k).positive
  · intro j k n hn
    have hl : n≤20 := (empty.higher hn).trans (by decide)
    rw [(hr j).record,(hr k).record,point,point,(h j).valid.low hl,
      (h k).valid.low hl,(h j).all _ hn,(h k).all _ hn]
  intro j k hj
  apply inject_extra h he hm
  exact ((hr j).mark_eq (h j).valid).symm.trans (hj.trans ((hr k).mark_eq (h k).valid))

theorem close (hm : Different M) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ f : Label → Trial t, Bundle M f := by
  let u₀ : Charts M := fun j => Classical.choice (units (system M j))
  obtain ⟨ε,hε,h⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from
    self_mem_nhdsWithin).and (complete u₀)).exists
  obtain ⟨T,hT⟩ := h.exists
  filter_upwards [first hT] with t ht
  obtain ⟨f,hf⟩ := ht
  exact ⟨f,bundle hm hT hε hf⟩

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
