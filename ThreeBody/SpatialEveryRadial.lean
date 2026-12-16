module

public import ThreeBody.SpatialEveryTilt

/-! # What the ninth reading adds when angular momentum vanishes -/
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

lemma parallel_vector (hx : 0<‖x‖) (hy : ‖x‖^2*‖y‖^2=⟪x,y⟫^2) :
    y=(⟪x,y⟫/‖x‖^2) • x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm x y]
  field_simp
  linear_combination hy

lemma Site.spin_free (j : Site M e D f s) (H : MaximalFlight M P V D f)
    (hz : spinSquare M P V=0) :
    deriv (jacobi M f) s=(dilationAt M f s/inertiaAt M f s) • jacobi M f s := by
  have hi := j.speed_id H
  have hm := outer_pos M
  have hr := j.radius_pos
  rw [j.inertia,j.expansion,hz] at hi
  rw [j.inertia,j.expansion,mul_div_mul_left _ _ hm.ne']
  apply parallel_vector hr
  apply mul_left_cancel₀ (pow_pos hm 2).ne'
  linear_combination hi

lemma radial_tide (M : Masses) (hx : 0 < ‖x‖) (hd : ‖d‖=1) (a : ℝ) :
    tideRate M x (a • x) d= -3*a*tide M x d := by
  rw [tideRate,tide_eq hx hd,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

lemma Sight.spin_free_rate (j : Sight M e D f s d) (H : MaximalFlight M P V D f)
    (hz : spinSquare M P V=0) :
    tideRate M (jacobi M f s) (deriv (jacobi M f) s) d=
      -3*(dilationAt M f s/inertiaAt M f s)*tide M (jacobi M f s) d := by
  rw [j.spin_free H hz,radial_tide M j.radius_pos j.unit]

lemma Sight.extra (j : Sight M e D f s d) {z : Imprint}
    (hh : Augmented z b (inertiaAt M f) s) :
    Inclination z b (45/7*signature M*tideRate M (jacobi M f s) (deriv (jacobi M f) s) d)
      (inertiaAt M f) s := by
  have h : ∃ A r,
      Inclination A r (45/7*signature M*tideRate M (jacobi M f s) (deriv (jacobi M f) s) d)
        (inertiaAt M f) s :=
    ⟨⟨_,_,_,_,_,_,_⟩,_,rfl,rfl,j.seven_limits⟩
  obtain ⟨A,r,hA⟩ := h
  obtain ⟨rfl,rfl⟩ := Fork.extra_unique hh hA.eight
  exact hA

lemma Eight.upgrade (mt : Eight (inertiaAt M f) s (inertiaAt N g) t)
    (j : Sight M e D f s d) (k : Sight N h F g t w)
    (hi : tideRate M (jacobi M f s) (deriv (jacobi M f) s) d =
      tideRate N (jacobi N g t) (deriv (jacobi N g) t) w) :
    Nine (inertiaAt M f) s (inertiaAt N g) t := by
  obtain ⟨z,b,hp,hq⟩ := mt
  have hs := (j.six.unique hp.2.2).1.trans (hq.2.2.unique k.six).1
  refine ⟨z,b,_,j.extra hp,?_⟩
  rw [hs,hi]
  exact k.extra hq

end ThreeBody.Space.Tidal.LongRange.Impact
