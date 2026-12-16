module

public import ThreeBody.SpatialParametersSmooth

/-! # Some member of the fixed list of nine varies on every infinite patch -/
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


namespace Parameters
open MeasurementDimension
open Lift.Sparse
variable {a b : Params} {j : Data}

/-- On this patch the positive sign of the cosine fixes the labeling.
One tag therefore determines the entire parameter vector. -/
theorem pinned {J : Coeff} (ha : a∈domain) (hb : b∈domain)
    (hu : Sparse.Input J (data a)) (hv : Sparse.Input J (data b)) (hs : tag (data a)=tag (data b)) :
    a=b := by
  obtain ⟨hr,he⟩ := match_geometry hu hv hs
  obtain ⟨hz,hw,hy⟩ := he.resolve_right (fun h =>
    (show 0<a 1 from ha.2.1).not_ge (h.1.trans_le (neg_nonpos.mpr hb.2.1.le)))
  have hh : a 6=b 6 := hr.single
  have h₀ : a 0=b 0 := by
    have hm : a 0*a 6=b 0*b 6 := hr.size
    rw [hh] at hm
    exact mul_right_cancel₀ hb.2.2.2.1.ne' hm
  have h₇ : a 7=b 7 := by
    apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
    have hm : a 6+2*(a 7)^3/9=b 6+2*(b 7)^3/9 := hr.total
    rw [hh] at hm
    change (a 7)^3=(b 7)^3
    linear_combination 9/2 * hm
  funext i
  fin_cases i
  · exact h₀
  · exact hz
  · exact hr.radial
  · exact hy
  · exact hr.speed
  · exact hr.signed
  · exact hh
  · exact h₇
  exact hw

lemma fits (ha : a∈domain) :
    Sparse.Input (record (data a)) (data a) := by
  refine (input_iff (possible ha)).mpr fun n hn => ?_
  exact ((possible ha).low (by have := nine_small hn;omega)).symm

/-- An infinite family in this patch cannot have all nine chosen
coefficients constant. -/
lemma varying {U : Set Params} (hd : U⊆domain) (hu : U.Infinite) :
    ∃ k∈Sparse.nine, ∃ a∈U, ∃ b∈U, record (data a) k < record (data b) k := by
  by_contra! h
  obtain ⟨u,h₀⟩ := hu.nonempty
  let J := record (data u)
  have hh (x : Params) (hx : x∈U) : Sparse.Input J (data x) := by
    apply (input_iff (possible (hd hx))).mpr
    intro k hk
    rw [←(possible (hd hx)).low (by have := nine_small hk;omega : k≤20)]
    exact le_antisymm (h k hk u h₀ x hx) (h k hk x hx u h₀)
  obtain ⟨s,_,hs⟩ := tags (J:=J)
  have hm : MapsTo (fun x => tag (data x)) U ↑s :=
    fun x hx => hs _ ⟨_,hh x hx,rfl⟩
  have hi : InjOn (fun x => tag (data x)) U :=
    fun _ ha _ hb => pinned (hd ha) (hd hb) (hh _ ha) (hh _ hb)
  exact hu (Set.Finite.of_injOn hm hi (Finset.finite_toSet s))

end Parameters
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
