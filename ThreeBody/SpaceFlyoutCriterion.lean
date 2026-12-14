module

public import ThreeBody.SpaceFlyoutForever

/-! # Eliminating the auxiliary constants from the escape test. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

/-- Direct test on positions and velocities in an arbitrary inertial frame.
All terms are evaluated at a single time. No trial orbit or estimated future
distance is used. The final comparison is squared to avoid a square root. -/
structure Criterion (M : Masses) (P Z : Triple3) : Prop where
  aspect : 4 * ‖pair P‖ < ‖offset M P‖
  outward : 0 < speed M P Z
  excess : 0 < credit M P Z
  energy : 4 * (M.G*M.m₂*M.m₃) <
    ‖offset M P‖ * (outerMass M*credit M P Z/2 - M.energyOf P Z)
  spin : (M.G*M.m₁)^2 < 144 * credit M P Z * (Burrau.turn P Z)^2

def pace (M : Masses) (P Z : Triple3) := √(credit M P Z)
def saved (M : Masses) (P Z : Triple3) :=
  |Burrau.turn P Z| - M.G*M.m₁ / (12 * pace M P Z)

lemma Criterion.choose (h : Criterion M P Z) :
    ∃ L, Ready M L (pace M P Z) (saved M P Z) (M.energyOf P Z) P Z := by
  have hr := lt_of_le_of_lt
    (mul_nonneg (by norm_num : (0:ℝ)≤4) (norm_nonneg (pair P))) h.aspect
  have hv : 0 < pace M P Z := Real.sqrt_pos.mpr h.excess
  have hv₂ : pace M P Z ^ 2 = credit M P Z := Real.sq_sqrt h.excess.le
  have hs : 0 < saved M P Z := by
    rw [saved,sub_pos,div_lt_iff₀ (by positivity)]
    by_contra! ht
    have hb := pow_le_pow_left₀ (by positivity) ht 2
    rw [mul_pow,sq_abs,mul_pow,hv₂] at hb
    linarith only [h.spin,hb]
  have hi := (mul_pos (mul_pos M.grav M.h₂) M.h₃)
  have hb : M.G*M.m₂*M.m₃ <
      ‖offset M P‖/4 * budget M (pace M P Z) (M.energyOf P Z) := by
    rw [budget,hv₂]
    linarith only [h.energy]
  have hp := pos_of_mul_pos_right (hi.trans hb) (by positivity)
  have hl := (div_lt_iff₀ hp).mpr hb
  have ht := max_lt (by linarith only [h.aspect] : ‖pair P‖ < ‖offset M P‖/4) hl
  obtain ⟨L,h₁,h₂⟩ := exists_between ht
  obtain ⟨hx,hy⟩ := max_lt_iff.mp h₁
  refine ⟨L,⟨⟨(norm_nonneg _).trans_lt hx,hv,hs,(div_lt_iff₀ hp).mp hy⟩,hx,
    by linarith only [h₂],h.outward,hv₂.le,?_⟩⟩
  rw [saved,sub_add_cancel]

lemma Ready.criterion (h : Ready M L v j e P Z) (he : M.energyOf P Z ≤ e) :
    Criterion M P Z := by
  have hv := h.test.pace
  have hs := h.test.spin
  have hc := h.surplus
  have hb : budget M v e ≤ outerMass M*credit M P Z/2 - M.energyOf P Z := by
    rw [budget]
    linarith only [mul_le_mul_of_nonneg_left hc (outer_pos M).le,he]
  refine ⟨by linarith only [h.dist,h.small],h.forward,(by positivity : 0 < v^2).trans_le hc,?_,?_⟩
  · have hp := h.test.positive
    linarith only [h.test.threshold,
      mul_lt_mul_of_pos_right h.dist hp,
      mul_le_mul_of_nonneg_left hb (norm_nonneg (offset M P))]
  have ht : M.G*M.m₁ < |Burrau.turn P Z| * (12*v) :=
    (div_lt_iff₀ (by positivity)).mp (by linarith only [hs,h.rotation])
  have hh := pow_lt_pow_left₀ ht (mul_pos M.grav M.h₁).le (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow |Burrau.turn P Z|,sq_abs,mul_pow (12:ℝ)] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg (Burrau.turn P Z))]

theorem criterion_iff : Criterion M P Z ↔
    ∃ L v j, Ready M L v j (M.energyOf P Z) P Z := by
  constructor
  · intro h
    obtain ⟨L,hL⟩ := h.choose
    exact ⟨L,_,_,hL⟩
  rintro ⟨L,v,j,h⟩
  exact h.criterion le_rfl

end Flyout

end ThreeBody.Space
