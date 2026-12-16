module

public import ThreeBody.SpatialPrefixPhysical

/-! # An entire interval can be attained with one mass triple and one angular momentum vector -/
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

open Counts
namespace Prefix

variable {J : Coeff} {j : Data} {b : ℝ × ℝ × ℝ}
variable {X Y Z : Trial t}

open Continuum

/-- Every admissible choice of the velocity projection with nonzero
transverse motion gives regular starts and all-time histories. -/
lemma realize (hi : Possible i) (hs : ScaleFor i M R ℓ) (hv : i.p^2 < i.V) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t,
      Profile M i.I (2*i.I*i.p) (energy i) (angular i) X ∧
        ∀ n, Sweep.readings X.size t n=record i n := by
  filter_upwards [hs.launch hi] with t ht
  obtain ⟨Q,V,D,f,j⟩ := ht
  refine ⟨j.trial,⟨rfl,j.global hv,j.run.positive,j.run.ordinary,
    fun _ hs => (j.run.before _ hs).2,j.run.sight.zero,?_,?_,j.data.signed.symm,j.vector⟩,
    j.whole.reads⟩
  · change inertiaAt M f t=i.I
    rw [j.run.sight.inertia,j.run.place,Lift.length hs.far,hs.weight]
  change deriv (inertiaAt M f) t=2*i.I*i.p
  have h₁ := j.run.sight.expansion
  rw [j.run.place,j.run.rate,Lift.radial,dilationAt] at h₁
  change deriv (inertiaAt M f) t/2=outerMass M*(R^2*i.p) at h₁
  rw [←mul_assoc,hs.weight] at h₁
  linarith only [h₁]

lemma free_realize (hi : MatchAt J n i) (hf : Free n i) (hs : ScaleFor i M R ℓ)
    {x₀ : ℝ} (hx : x₀ ∈ Icc (ends n i).1 (ends n i).2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t,
      Profile M i.I (2*i.I*i.p) (energy i) (angular i) X ∧
        (∀ m≤n, Sweep.readings X.size t m=J m) ∧ Sweep.readings X.size t 16=x₀ := by
  obtain ⟨b,hj,he⟩ := free_fill hi hf hx
  let j := setY i b
  have hs' : ScaleFor j M R ℓ := by
    obtain ⟨a,b,c,d,e,f,g,h,k⟩ := hs
    exact ⟨a,b,c,d,e,f,g,h,k⟩
  filter_upwards [realize hj.possible hs' hf.2.1] with t h
  obtain ⟨X,hX,hr⟩ := h
  refine ⟨X,hX,?_,(hr 16).trans ((hj.possible.low (by decide : 16≤20)).trans he)⟩
  intro m hm
  exact (hr m).trans ((hj.possible.low (by have := hi.high;omega : m≤20)).trans (hj.agrees m hm))

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
