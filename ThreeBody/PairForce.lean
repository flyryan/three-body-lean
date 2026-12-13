module

public import ThreeBody.PairSpin

/-! # The exact torque on a pair from the remaining body -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody.Axis
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E}

def force (M : Masses) (Q : Bodies E) :=
  M.G*M.m₁/(M.m₂+M.m₃) * ((‖Q.2.2-Q.1‖^3)⁻¹-(‖Q.2.1-Q.1‖^3)⁻¹)

def along (M : Masses) (Q : Bodies E) :=
  -M.G*((M.m₂+M.m₃)*(‖x Q‖^3)⁻¹+
    M.m₁/(M.m₂+M.m₃)*(M.m₂*(‖Q.2.2-Q.1‖^3)⁻¹+M.m₃*(‖Q.2.1-Q.1‖^3)⁻¹))

theorem accel (M : Masses) (Q : Bodies E) :
    x (M.accel Q) = along M Q • x Q + force M Q • y M Q := by
  have h := add_pos M.h₂ M.h₃
  unfold along force y x rightGap Masses.accel pull
  match_scalars <;> field_simp <;> ring

theorem force_pos (h : M.m₂ ≤ M.m₃) (hq : triangle Q)
    (hp : 0 < ⟪x Q,y M Q⟫) : 0 < force M Q := by
  have ht := div_pos (mul_pos M.grav M.h₁) (add_pos M.h₂ M.h₃)
  obtain ⟨_,_,hh⟩ := lengths (ordinary_triangle M hq)
  apply mul_pos ht
  apply sub_pos.mpr
  simpa only [one_div] using one_div_lt_one_div_of_lt (pow_pos hh 3)
    (pow_lt_pow_left₀ (closer h hp) hh.le (by decide : 3 ≠ 0))

end ThreeBody.Axis
