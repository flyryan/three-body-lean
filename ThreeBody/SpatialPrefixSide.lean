module

public import ThreeBody.SpatialPrefixShared

/-! # Right angles, the remaining sign and equality up to exchange of the partners -/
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

/-- When the pair meets at a right angle, the fifteenth coefficient
supplies the product missed by the thirteenth. -/
lemma across (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hr : Rel i j) (hz : i.z=0) (hn : n=15) : i.w*i.y=j.w*j.y := by
  have hz' := sq_eq_zero_iff.mp (show j.z^2=0 by rw [←hr.cosine,hz];norm_num)
  have ht : i.c15=j.c15 := (hi.agrees 15 hn.ge).trans (hj.agrees 15 hn.ge).symm
  simp only [Data.c15,hz,hz',hr.size,hr.cusp,hr.total,hr.single,hr.radial,
    hr.signed,hr.speed] at ht
  apply mul_left_cancel₀ (mul_pos hj.possible.cusp hj.possible.single).ne'
  linear_combination -7*ht

lemma zero_lateral (hi : Possible i) (hz : i.z=0) (hp : ¬ i.p^2 < i.V) : i.y=0 := by
  have he := hi.gram
  rw [hz,mul_zero,sub_zero,le_antisymm (le_of_not_gt hp) hi.speed,sub_self,mul_zero] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

/-- The sign of the product is invariant under exchange of the two partners. -/
def side (i : Data) : Bool := decide (0 ≤ i.z*i.w)

lemma Rel.product (hr : Rel i j) (hs : side i=side j) : i.z*i.w=j.z*j.w := by
  have hsq : (i.z*i.w)^2=(j.z*j.w)^2 := by rw [mul_pow,mul_pow,hr.cosine,hr.split]
  have hsign : (0 ≤ i.z*i.w) ↔ (0 ≤ j.z*j.w) := by
    have hq := congrArg (fun u : Bool => u=true) hs
    apply Iff.of_eq
    simpa only [side,decide_eq_true_eq] using hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · exact h
  by_cases hp : 0 ≤ i.z*i.w
  · linarith only [h,hp,hsign.mp hp]
  linarith only [h,hp,mt hsign.mpr hp]

def Aligned (i j : Data) : Prop :=
  (i.z=j.z ∧ i.w=j.w ∧ i.y=j.y) ∨ (i.z= -j.z ∧ i.w= -j.w ∧ i.y= -j.y)

lemma along (hr : Rel i j) (hz : i.z≠0) (hs : side i=side j) : Aligned i j := by
  have hw := hr.product hs
  have hy := hr.mixed
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr.cosine with h|h
  · rw [←h] at hw hy
    exact Or.inl ⟨h,mul_left_cancel₀ hz hw,mul_left_cancel₀ hz hy⟩
  rw [show j.z= -i.z by linarith only [h],neg_mul,←mul_neg] at hw hy
  exact Or.inr ⟨h,mul_left_cancel₀ hz hw,mul_left_cancel₀ hz hy⟩

lemma aligned (hi : MatchAt J n i) (hj : MatchAt J n j) (hr : Rel i j)
    (hf : ¬Free n i) (hs : side i=side j) : Aligned i j := by
  by_cases hz : i.z=0
  · have hz' := sq_eq_zero_iff.mp (show j.z^2=0 by rw [←hr.cosine,hz];norm_num)
    by_cases hv : i.p^2 < i.V
    · have hw : i.w≠0 := fun e => hf ⟨hz,hv,.inr e⟩
      have hn : n≠14 := fun e => hf ⟨hz,hv,.inl e⟩
      have hy := across hi hj hr hz
        (by have := hi.low;have := hi.high;omega)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr.split with h|h
      · rw [←h] at hy
        exact Or.inl ⟨hz.trans hz'.symm,h,mul_left_cancel₀ hw hy⟩
      rw [show j.w= -i.w by linarith only [h],neg_mul,←mul_neg] at hy
      exact Or.inr ⟨by rw [hz,hz',neg_zero],h,mul_left_cancel₀ hw hy⟩
    have hy := zero_lateral hi.possible hz hv
    have hy' := zero_lateral hj.possible hz' (by rwa [←hr.radial,←hr.speed])
    simpa only [Aligned,hz,hz',hy,hy',neg_zero,true_and,and_true] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp hr.split)
  exact along hr hz hs

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
