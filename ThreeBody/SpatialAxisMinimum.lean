module

public import ThreeBody.SpatialAxisControl

/-! # A uniform positive lower bound for every nonzero transverse speed -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

open Flyout (innerMass outerMass inner_pos outer_pos)
open Detection (innerRadius outerRadius rho positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)
open Ejection.Line (pt flip)
open BoundedPair (lengthAt curve)

namespace Example
open BoundedPair (Tail Opening clearance)

namespace Control
variable (i : Control u D f)
include i

lemma law (ht : 0 ≤ t) : Physical system (system.energyOf points (velocities u)) f t :=
  i.launch.flight.laws t (i.times ht)

lemma orbit (ht : 0 ≤ t) (hr : 0 < lengthAt f t) : Sundman.ordinary (f t) :=
  Ejection.outside_regular (i.outside ht) hr

lemma kinetic (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    16/25 ≤ ‖Flyout.offset system (deriv f t)‖^2 ∧
      ‖Flyout.offset system (deriv f t)‖^2 ≤ 1 := by
  have hh := slows i.launch rfl (symmetry u).1 (symmetry u).2 (i.times ht) ht
    (fun s hs => (by norm_num : (0:ℝ)<4/5).trans (i.speed s hs))
  have hd : deriv (jacobi system f) t = Flyout.offset system (deriv f t) :=
    (Flyout.offset_deriv system ((i.law ht).regular ho).2.1.hasDerivAt).deriv
  rw [hd,offset_vel,Ejection.Line.pt_norm] at hh
  have hf : 0 < ‖jacobi system f t‖ :=
    (by linarith only [ht] : 0 < 24+4/5*t).trans_le (i.away _ ht)
  have hl := (i.speed _ ht).le.trans ((le_abs_self _).trans
    (Early.projection _ (deriv (jacobi system f) t) hf))
  rw [hd] at hl
  exact ⟨by nlinarith only [hl],by rwa [abs_one,one_pow] at hh⟩

lemma pair_budget (ht : 0 ≤ t) (hr : 0 < lengthAt f t) :
    -(13/3) ≤ ‖pair (deriv f t)‖^2 - 4/lengthAt f t ∧
    ‖pair (deriv f t)‖^2 - 4/lengthAt f t ≤ -3 := by
  have ho := i.orbit ht hr
  have he := ((i.law ht).regular ho).1
  rw [Masses.energyOf,Flyout.kinetic_identity,masses.2.1,masses.2.2.1] at he
  have hb : 1/lengthAt f t ≤ system.binding (f t) := by
    simp only [Masses.binding,system,one_mul,lengthAt,innerRadius,pair]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hh := BoundedPair.binding_le system (by norm_num : (0:ℝ)<22)
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤4/5) ht)).trans (i.far ht))
  rw [masses.2.2.2.2,masses.2.2.1,masses.2.2.2.1] at hh
  change system.binding (f t) ≤ 1/lengthAt f t + _ at hh
  obtain ⟨ha,hc⟩ := i.kinetic ht ho
  obtain ⟨hl,hu⟩ := budget i.small
  rw [div_eq_mul_one_div 4]
  constructor <;> linarith only [hh,hb,ha,hc,hl,hu,he]

lemma spin_formula (ht : 0 ≤ t) :
    u^2 = lengthAt f t ^2 * ‖pair (deriv f t)‖^2 - ⟪pair (f t),pair (deriv f t)⟫^2 := by
  rw [←i.norm_sq (i.times ht),spin,moment_norm]
  rfl

lemma bound_above (ht : 0 ≤ t) (hr : 0 < lengthAt f t) :
    u^2 ≤ 4*lengthAt f t-3*lengthAt f t^2 := by
  have hh := mul_le_mul_of_nonneg_right (i.pair_budget ht hr).2 (sq_nonneg (lengthAt f t))
  rw [sub_mul,show 4/lengthAt f t * lengthAt f t^2 = 4*lengthAt f t by field_simp] at hh
  linarith only [i.spin_formula ht,hh,sq_nonneg ⟪pair (f t),pair (deriv f t)⟫]

theorem minimum (ht : 0 ≤ t) : u^2/4+3*u^4/64 ≤ lengthAt f t := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  rcases hr.eq_or_lt with h|h
  · have hv := BoundedPair.turn_zero (show innerRadius (f t) = 0 from h.symm)
    rw [i.constant (i.times ht)] at hv
    have hh := congrArg norm hv
    rw [Ejection.Line.pt_norm,norm_zero,abs_eq_zero] at hh
    simpa only [hh,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      zero_div,mul_zero,add_zero] using hr
  have hh := i.bound_above ht h
  have hv : u^2/4 ≤ lengthAt f t := by linarith only [hh,sq_nonneg (lengthAt f t)]
  have hh' := pow_le_pow_left₀ (by positivity) hv 2
  linarith only [hh,hh']

end Control
end Example

end Tidal.Isosceles

end ThreeBody.Space
