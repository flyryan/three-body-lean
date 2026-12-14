module

public import ThreeBody.SpatialBurrauRadius

/-! # Outer acceleration and total torque on the pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

def tide (P : Triple3) := (3:ℝ) • (pull (P.2.1-P.1) - pull (P.2.2-P.1))

lemma inner_law (P : Triple3) :
    pair (masses.accel P) = tide P - (9:ℝ) • pull (pair P) := by
  simp only [pair,Masses.accel,Seven.masses,tide]
  module

lemma outer_law (P : Triple3) :
    away (masses.accel P) =
      (16/3:ℝ) • pull (P.2.1-P.1) + (20/3:ℝ) • pull (P.2.2-P.1) := by
  simp only [away,Masses.accel,Seven.masses]
  module

lemma Corridor.outer_force (h : Corridor P s) (hs : 0 ≤ s) :
    ‖away (masses.accel P)‖ ≤ 12/(28+s)^2 := by
  rw [outer_law]
  have hd : 0 < 28+s := by linarith
  obtain ⟨ha,hb⟩ := h.bounds
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 16/3),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 20/3)]
  have ha' := Newton.Tight.pull_size hd ha
  have hb' := Newton.Tight.pull_size hd hb
  simp only [div_eq_mul_inv] at ha' hb' ⊢
  linarith only [ha',hb']

lemma Corridor.tidal (h : Corridor P s) (hs : 0 ≤ s) :
    ‖tide P‖ ≤ 12/(28+s)^3 := by
  have hd : 0 < 28+s := by linarith
  have hb := Newton.pull_lip hd h.bounds.2 h.bounds.1
  rw [sub_sub_sub_cancel_right,←show pair P = P.2.2-P.2.1 from rfl, norm_sub_rev (pull _)] at hb
  rw [tide,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  have ht := div_le_div_of_nonneg_right h.upper (pow_nonneg hd.le 3)
  simp only [div_eq_mul_inv] at hb ht ⊢
  linarith only [hb,ht]

lemma spin_rate (P : Triple3) :
    turn P (masses.accel P) = det (pair P) (tide P) := by
  rw [turn,inner_law]
  simp only [det,pull,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma Corridor.torque (h : Corridor P s) (hs : 0 ≤ s) :
    |turn P (masses.accel P)| ≤ 2/(28+s)^2 := by
  rw [spin_rate]
  apply (abs_det _ _).trans
  have hd : 0 < 28+s := by linarith
  calc
    _ ≤ 4*(12/(28+s)^3) :=
      mul_le_mul (by linarith [h.upper]) (h.tidal hs) (norm_nonneg _) (by norm_num)
    _ ≤ 2/(28+s)^2 := by
      field_simp
      linarith

end Burrau

end ThreeBody.Space
