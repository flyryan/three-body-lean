module

public import ThreeBody.SpaceFlyoutReduceHistory
public import ThreeBody.SpaceFlyoutShiftHeat

/-! # The spectator's area through an inner collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
lemma moment_chain {u v : ℝ → E} {z : E} (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v z t) :
    HasDerivAt (fun a => moment (u a) (v a)) (moment (u t) z) t := by
  have dm (i j : Fin 3) :
      HasDerivAt (fun a => u a i*v a j - u a j*v a i)
        (u t i*z j - u t j*z i) t := by
    convert! ((coord_deriv hu i).mul (coord_deriv hv j)).sub
      ((coord_deriv hu j).mul (coord_deriv hv i)) using 1
    ring
  apply vector_rate
  intro i
  fin_cases i
  · exact dm 1 2
  · exact dm 2 0
  exact dm 0 1

theorem opposite (x y : E) :
    moment y (farForce x y) = (-(3/4):ℝ) • moment x (Slow.tide x y) := by
  rw [farForce,Slow.tide,Slow.combine,show (1:ℝ)/2-1 = -(1/2) by norm_num]
  ext i
  fin_cases i <;> simp [moment,pull,node] <;> ring

def transverse (f : ℝ → Triple3) (t : ℝ) :=
  moment (jacobi mass f t) (deriv (jacobi mass f) t)

lemma outer_rate (h : Trial p k D f) (ht : 0 ≤ t) :
    HasDerivAt (transverse f)
      ((-(3/4):ℝ) • moment (pair (f t)) (Bounds.field mass (f t))) t := by
  have hx := (Ejection.spectator_diff (h.physical ht) (h.tail.apart ht)).hasDerivAt
  have hv := Ejection.spectator_law h.run.flight (h.tail.future ht) (h.tail.apart ht)
  have he := moment_chain hx hv
  rw [←far_eq,opposite,jacobi,tide_eq] at he
  exact he

lemma no_initial (h : Trial p k D f) : transverse f 0 = 0 := by
  rw [transverse,h.start_speed,jacobi,h.run.position,initial_offset]
  ext i; fin_cases i <;> simp [moment] <;> ring

lemma small_outside (h : Trial p k D f) (ht : 0 ≤ t) :
    ‖transverse f t‖ ≤ 1/200000 := by
  have hx := Shift.Cost.over h (m:=transverse f) (by norm_num : (0:ℝ) < 2)
    (fun u hu => ⟨_,outer_rate h hu,by
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3/4)]
      have he := h.tail.positive hu
      apply le_trans (mul_le_mul_of_nonneg_left (Shift.Cost.torque_size h hu) (by norm_num))
      field_simp
      norm_num⟩) le_rfl ht
  rw [no_initial h,sub_zero,clearance,initial_radius h.run] at hx
  apply hx.trans
  rw [div_le_iff₀ (by have := h.fast;norm_num;positivity)]
  linarith only [h.fast]

end Tidal.Shooting.Moments

end ThreeBody.Space
