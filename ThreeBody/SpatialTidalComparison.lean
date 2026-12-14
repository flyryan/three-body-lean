module

public import ThreeBody.SpatialTidalWitness

/-! # Examples separating the two sufficient tests in both directions -/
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

namespace Example
open Seven (vector)

/-- Two tangent-line lower bounds at 15/8 and 9/8.
Together they rule out every radius in the older energy test. -/
lemma tangent (hl : 0 < l) (hd : 0 < 3-l) :
    175/128 < 2/l + 2/(5*(3-l)^2) := by
  have ha : 4/(15/8)-2*l/(15/8)^2 ≤ 2/l := by
    field_simp
    linarith only [sq_nonneg (l-15/8)]
  have hb : 2/5*(3/(9/8)^2-2*(3-l)/(9/8)^3) ≤ 2/(5*(3-l)^2) := by
    field_simp
    linarith only [mul_nonneg (sq_nonneg ((3-l)-9/8))
      (show 0 ≤ 2*(3-l)+9/8 by linarith only [hd])]
  norm_num at ha hb
  linarith only [ha,hb,hd]

theorem misses_terminal (l v : ℝ) :
    ¬ Terminal equal (sites 3) (velocities (9/8)) l v := by
  intro h
  have hs := h.energy
  have hv := h.kinetic
  have hd := h.clear
  have hl := h.size
  have hp := h.fast
  have hr := (sizes 3 (by norm_num)).2
  rw [hr] at hd
  rw [hr,specific_eq _ (by norm_num)] at hs
  rw [hr,speed_eq _ (by norm_num)] at hv
  norm_num [equal,gm,Masses.total] at hv hs
  have h₁ : 0 ≤ √(2*2*l)/(v*(3-l)^2) := by positivity
  have h₂ : 2/l < 175/128 := by norm_num at h₁; linarith only [hs,h₁]
  have h₃ : 1 < l := by
    rw [div_lt_iff₀ hl] at h₂
    linarith only [h₂]
  have h₄ : v ≤ 5 := by
    have hz : 0 < 6/(3-l) := by positivity
    nlinarith only [hv,hz]
  have h₅ : 2 ≤ √(2*2*l) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hh := div_le_div₀ (by positivity) h₅ (by positivity)
    (mul_le_mul_of_nonneg_right h₄ (sq_nonneg (3-l)))
  norm_num at hh
  linarith only [hs,hh,tangent hl hd]

/-- The extra angular reserve matters. A radial pair can satisfy the
report's inequalities while having no such reserve in any orientation. -/
theorem radial :
    Terminal equal (sites 10) (velocities 0) 2 4 ∧
      ∀ b : Bounds equal, ¬ b.Check (sites 10) (velocities 0) := by
  have hv := speed_eq 0 (by norm_num : (0:ℝ) < 10)
  have hq := (sizes 10 (by norm_num)).2
  refine ⟨⟨by norm_num,by rw [hv]; norm_num,by rw [hq]; norm_num,by norm_num,?_,?_⟩,?_⟩
  · rw [hv,hq]
    norm_num [equal,Masses.total]
  · rw [specific_eq _ (by norm_num),hq]
    norm_num [equal,gm]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  intro b hb
  have hh := hb.rotating
  rw [spin_eq _ le_rfl] at hh
  exact (not_lt.mpr hh) (add_pos_of_pos_of_nonneg b.angular (b.cost_nonneg b.torque_pos.le _))

end Example

end Tidal

end ThreeBody.Space
