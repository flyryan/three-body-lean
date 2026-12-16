module

public import ThreeBody.SpatialFourthOrbit
public import ThreeBody.SpatialReadingLower

/-! # The least observation order for an eligible axial collision at each mass ratio -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


namespace Ambiguous

lemma Eligible.band (j : Eligible M P V D f t d) : FourthBand M P V D f t d :=
  ⟨j.toSight,by rw [j.axis,Axial.fourth]; norm_num⟩

theorem Eligible.fourteen (j : Eligible M P V D f t d) (H : MaximalFlight M P V D f) :
    DeterminesAt 14 M P V D f t := by
  apply j.band.alone H j.moving j.sign
  refine ⟨le_rfl,Or.inl ?_⟩
  have he := axial_projection j.radius_pos j.unit j.axis
  rw [j.unit,one_pow,mul_one] at he
  intro hz
  rw [hz,zero_pow (by decide)] at he
  exact (pow_pos j.radius_pos 2).ne' he

theorem Example.separated (k : Example M N P V Q W D F f g t w) :
    ¬Jet 14 (inertiaAt M f) t (inertiaAt N g) t :=
  fun h => k.distinct ((k.axial.fourteen k.one k.two).mp ⟨k.sight.here,h⟩)

/-- The threshold only concerns the earlier orders. There is no
upper restriction on the positive mass ratio for order fourteen. -/
theorem uniform_iff (hr : 0<r) :
    UniformOrder r n ↔ 14 ≤ n ∨ (12 ≤ n ∧ r≤threshold) := by
  constructor
  · intro h
    have hl : 12 ≤ n := by
      by_contra! h'
      exact below hr (by omega) h
    by_cases hn : 14 ≤ n
    · exact Or.inl hn
    refine Or.inr ⟨hl,(thirteen_iff hr).mp ?_⟩
    intro M P V D f t d hm H j
    exact DeterminesAt.raise (h hm H j) H j.here (by omega)
  intro h M P V D f t d hm H j
  rcases h with hn|⟨hn,ht⟩
  · exact DeterminesAt.raise (j.fourteen H) H j.here hn
  exact DeterminesAt.raise ((twelve_iff hr).mpr ht hm H j) H j.here hn

open scoped Classical in
theorem minimum (hr : 0<r) :
    IsLeast {n : ℕ | UniformOrder r n} (if r≤threshold then 12 else 14) := by
  simp only [IsLeast,mem_ofPred_eq,lowerBounds,uniform_iff hr]
  split
  · rename_i h
    simp only [h,and_true]
    exact ⟨Or.inr le_rfl,fun _ ha => by omega⟩
  · rename_i h
    simp [h]

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
