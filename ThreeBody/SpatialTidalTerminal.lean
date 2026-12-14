module

public import ThreeBody.SpatialTidalEscape

/-! # A sufficient angular reserve for the terminal escape criterion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

/-- Specific energy test of Lemma 6 of the September 2026 interim report,
in units allowing any positive gravitational constant. Here L=G(b+c)/η.
The report takes v at its largest permitted value. Allowing any positive
lower bound gives the same existential condition on the starting state. -/
structure Terminal (M : Masses) (P Z : Triple3) (L v : ℝ) : Prop where
  size : 0 < L
  outward : 0 < Flyout.speed M P Z
  clear : 0 < ‖Flyout.offset M P‖-L
  fast : 0 < v
  kinetic : v^2 ≤ Flyout.speed M P Z^2 - 2*(M.G*M.total)/(‖Flyout.offset M P‖-L)
  energy : specific M P Z + M.G*M.m₁*√(2*gm M*L)/(v*(‖Flyout.offset M P‖-L)^2)
    < -(gm M/L)

variable {L : ℝ}

def loss (M : Masses) (P : Triple3) (L v : ℝ) :=
  3*(M.G*M.m₁)*L^2/(4*v*(‖Flyout.offset M P‖-L)^2)

def test (M : Masses) (hL : 0 < L) (hv : 0 < v) (hj : 0 < j) : Bounds M where
  L := L
  w := 1
  v := v
  j := j
  length := hL
  coversB := by linarith only [Flyout.split M,right_pos M]
  coversC := by linarith only [Flyout.split M,left_pos M]
  pace := hv
  angular := hj

lemma full_gap (M : Masses) (P : Triple3) (hL : 0 < L) (hv : 0 < v) (hj : 0 < j) :
    (test M hL hv hj).gap P = ‖Flyout.offset M P‖-L := by simp [test,Bounds.gap]

/-- For the same L and v, the work estimate is exactly half as large. -/
theorem half_work (M : Masses) (P : Triple3) (hL : 0 < L) (hv : 0 < v) (hj : 0 < j) :
    let b := test M hL hv hj
    2*b.tail b.work P = M.G*M.m₁*√(2*gm M*L)/(v*(‖Flyout.offset M P‖-L)^2) := by
  have hp := gm_pos M
  have he : √(2*gm M*L) = 2*√(gm M*L/2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  dsimp only [Bounds.tail,Bounds.work,Bounds.cap]
  rw [full_gap,he]
  dsimp only [test]
  simp only [div_eq_mul_inv,mul_inv_rev]
  norm_num
  ring

lemma full_torque (M : Masses) (P : Triple3) (hL : 0 < L) (hv : 0 < v) (hj : 0 < j) :
    let b := test M hL hv hj
    b.tail b.torque P = loss M P L v := by
  dsimp only [Bounds.tail,Bounds.torque,loss]
  rw [full_gap]
  dsimp only [test]
  simp only [div_eq_mul_inv,mul_inv_rev]
  norm_num
  ring

/-- One additional strict inequality excludes the inner-collision alternative.
No lower bound of four times the binary size is required. -/
theorem Terminal.check (h : Terminal M P Z L v) (hj : loss M P L v < ‖spin P Z‖) :
    (test M h.size h.fast (sub_pos.mpr hj)).Check P Z := by
  let b := test M h.size h.fast (sub_pos.mpr hj)
  have hd := full_gap M P h.size h.fast (sub_pos.mpr hj)
  refine ⟨hd.symm ▸ h.clear,h.outward,?_,?_,?_⟩
  · rw [Bounds.surplus,hd]
    exact h.kinetic
  · have he := h.energy
    rw [←half_work M P h.size h.fast (sub_pos.mpr hj)] at he
    change specific M P Z + b.tail b.work P < -(gm M/L)
    linarith only [he,b.cost_nonneg b.work_pos.le P]
  rw [full_torque M P h.size h.fast (sub_pos.mpr hj)]
  exact (sub_add_cancel _ _).le

theorem Terminal.escape (h : Terminal M P Z L v) (hj : loss M P L v < ‖spin P Z‖) :
    ∃ D f, MaximalFlight M P Z D f ∧
      (test M h.size h.fast (sub_pos.mpr hj)).Future f D 0 :=
  (h.check hj).exists

end Tidal

end ThreeBody.Space
