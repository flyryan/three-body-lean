module

public import ThreeBody.SpatialPrefixMonotone

/-! # Only one interval of positive length can remain at order fifteen -/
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

/-- Different signed internal energy parameters would force the two actual fourteenth
coefficients into strict order. -/
lemma one_sign (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hz : i.z=0) (hz' : j.z=0) (hu : i.w=0) (hv : j.w=0) :
    i.a ≤ j.a := by
  by_contra! h
  have hc := low_equal hi hj hz hz'
  have hh : i.h < j.h := by
    linarith only [hc,(show Odd 3 from ⟨1,rfl⟩).strictMono_pow h]
  have hr := order_mix hi hj hu hv hh.le
  have hm := mul_le_mul hh.le hr hi.possible.mix.le hj.possible.single.le
  have hs := hi.eight.shift.symm.trans hj.eight.shift
  have hl := mul_le_mul_of_nonneg_left hh.le (sq_nonneg j.a)
  have ht := high_equal hi hj hz hz' hu hv
  unfold flat14 at ht
  rw [hs] at ht
  linarith only [ht,hm,hl,(show Odd 5 from ⟨2,rfl⟩).strictMono_pow h]

/-- In the right-angle equal-partner case orders zero through fourteen
already determine the entire signature. -/
lemma unique_key (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hz : i.z=0) (hz' : j.z=0) (hu : i.w=0) (hv : j.w=0) :
    key i=key j := by
  have ha := le_antisymm (one_sign hi hj hz hz' hu hv) (one_sign hj hi hz' hz hv hu)
  have hh := low_equal hi hj hz hz'
  rw [ha] at hh
  have he := add_right_cancel hh
  have hg := same_strength hi hj hu hv he
  simp only [key,signatureOf,side,ha,hg,he,hz,hz',hu,hv]

lemma varying (hi : MatchAt J n i) : (ends n i).1 < (ends n i).2 ↔ Free n i := by
  refine ⟨fun h => ?_,nontrivial hi.possible⟩
  by_contra hf
  simp [ends,hf] at h

/-- The union at fifteen has at most one nondegenerate interval. -/
theorem one_interval {a b : ℝ × ℝ} (hi : segment J 15 a) (hj : segment J 15 b)
    (ha : a.1<a.2) (hb : b.1<b.2) : a=b := by
  obtain ⟨i,hi,rfl⟩ := hi
  obtain ⟨j,hj,rfl⟩ := hj
  have hf := (varying hi).mp ha
  have hk := (varying hj).mp hb
  exact ends_eq hi hj (unique_key hi hj hf.1 hk.1
    (hf.2.2.resolve_left (by decide)) (hk.2.2.resolve_left (by decide)))

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
