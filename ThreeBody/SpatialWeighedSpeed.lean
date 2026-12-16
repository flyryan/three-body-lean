module

public import ThreeBody.SpatialWeighedUnits

/-! # Energy or angular momentum removes the binary energy sign -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}

variable {r₀ : Prior}

/-- One sign bit is needed only when neither invariant was supplied.
The final bit can be omitted in the zero-angular-momentum case. -/
def signs (r₀ : Prior) (i : Data) : Bool × Bool × Bool :=
  (if r₀.energy=none ∧ r₀.spin=none then decide (0 ≤ i.a) else false,
    decide (0 ≤ i.z),if r₀.spin=some 0 then false else decide (0 ≤ Sparse.centered i))

namespace Pair
variable (h : Pair r₀ i j)
include h

lemma signed (hs : signs r₀ i=signs r₀ j) : i.a=j.a := by
  have hr : j.Λ*(i.a-j.a)=0 → i.a=j.a :=
    fun h₀ => sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left h.bValid.cusp.ne')
  by_cases he : r₀.energy=none
  · by_cases hv : r₀.spin=none
    · have h₈ : i.c8=j.c8 := h.rows 8 (r₀.basic.2.2.2.2.1 he hv)
      rw [Data.c8,Data.c8,h.common.cusp] at h₈
      apply Sparse.sign_test
      · simpa only [signs,he,hv,ite_true,and_self] using congrArg Prod.fst hs
      exact mul_left_cancel₀ h.bValid.cusp.ne' (by linarith only [h₈])
    apply hr
    have heq := h.sixth (Or.inl he)
    rwa [h.supplied_spin hv,sub_self,mul_zero,zero_add] at heq
  apply hr
  by_cases hv : r₀.spin=none
  · linear_combination h.supplied_energy he - 9*h.sixth (Or.inr hv)
  have h₀ := h.supplied_energy he
  rw [h.supplied_spin hv,sub_self,mul_zero,zero_add] at h₀
  linear_combination h₀/10

lemma speed (hs : signs r₀ i=signs r₀ j) : i.V=j.V := by
  by_cases hv : r₀.spin=none
  · have hh := h.sixth (Or.inr hv)
    rw [h.signed hs,sub_self,mul_zero,add_zero] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h.bValid.size.ne')
  exact h.supplied_spin hv

lemma cosine (hs : signs r₀ i=signs r₀ j) : i.z=j.z := by
  have hc : i.c10=j.c10 := h.rows 10 r₀.basic.2.2.1
  rw [Data.c10,Data.c10,h.common.cusp,h.signed hs,h.common.pull,second,second] at hc
  apply Sparse.sign_test
  · exact congrArg (fun u : Bool × Bool × Bool => u.2.1) hs
  apply mul_left_cancel₀ (mul_pos h.bValid.cusp h.bValid.single).ne'
  linear_combination 35/12*hc

end Pair

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
