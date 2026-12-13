module

public import ThreeBody.MarkedFall
public import ThreeBody.PhysicalShapeForce

/-! # The trace of the force matrix in ordinary pair distances -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

namespace Flat
open Submodule
variable {z w : ℝ → State E} {R B : ℝ → Form} {e f : E}

lemma dual_metric (F : Gaps) :
    F.d^2 * (F.a^2 + F.l^2) = F.q + F.s ∧
    F.d^2 * (F.b^2 + F.j^2) = F.p + F.s ∧
    F.d^2 * ((F.a+F.b)^2 + (F.l+F.j)^2) = F.p + F.q := by
  have := F.dpos
  unfold Gaps.l Gaps.j Gaps.A Gaps.B
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> rw [F.dsq]
  · linear_combination (F.q+F.s) * F.unit
  · linear_combination (F.p+F.s) * F.unit
  linear_combination (F.p+F.q) * F.unit

lemma dual_weights (hf : M.Represents F) :
    F.k*F.p*(F.a^2 + F.l^2) = M.G*(M.m₁+M.m₂) ∧
    F.k*F.q*(F.b^2 + F.j^2) = M.G*(M.m₂+M.m₃) ∧
    F.k*F.s*((F.a+F.b)^2 + (F.l+F.j)^2) = M.G*(M.m₁+M.m₃) := by
  have := F.dpos
  have := M.total_pos
  obtain ⟨h₁,h₂,h₃⟩ := dual_metric F
  refine ⟨?_,?_,?_⟩ <;>
    apply mul_left_cancel₀ (sq_pos_of_pos F.dpos).ne' <;>
    rw [mul_left_comm] <;> first | rw [h₁] | rw [h₂] | rw [h₃]
  all_goals
    rw [M.factor_eq hf,Masses.factor,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2]
    field_simp
  ring

lemma load_trace (hf : M.Represents F) (he : ‖e‖ = 1) (Q : Bodies E) :
    (loadAt F Q).tr = M.G*((M.m₁+M.m₂)/(distances Q).1^3 +
      (M.m₂+M.m₃)/(distances Q).2.1^3 + (M.m₁+M.m₃)/(distances Q).2.2^3) := by
  have hh := (loadAt F Q).trace_identity e 0
  simp only [he,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,one_mul,
    neg_zero] at hh
  rw [← hh]
  simp only [loadAt,Gaps.project,F.quadratic,F.ux,F.wx,gap_sum,distances]
  obtain ⟨ha,hb,hc⟩ := dual_weights hf
  simp only [Gaps.u,Gaps.w,smul_zero,zero_add,add_zero,← add_smul,norm_smul,he,mul_one,
    Real.norm_eq_abs,sq_abs]
  simp only [← gap_sum]
  rw [mul_add,mul_add,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← ha,← hb,← hc]
  ring

end Flat

end Edge

end ThreeBody.Release
