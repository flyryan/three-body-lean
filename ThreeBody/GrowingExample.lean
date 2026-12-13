module

public import ThreeBody.InfiniteTime
public import ThreeBody.Scalene

/-! # An expanding scalene triangle with unequal masses and a contracting direction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Growing
open Axis
open Scalene (Plane xy)

def body (g : ℝ) (hg : 0 < g) : Masses :=
  ⟨3,2,1,g,by norm_num,by norm_num,by norm_num,hg⟩

def startQ : Bodies Plane := (xy 16 12,xy 0 0,xy 51 0)
def startV : Bodies Plane := (xy 35 (-12),xy 0 0,xy 102 0)

theorem geometry :
    triangle startQ ∧ d12 startQ = 20^2 ∧ d23 startQ = 51^2 ∧ d13 startQ = 37^2 := by
  simp only [triangle,Variational.independent,leftGap,rightGap,d12,d23,d13,
    startQ,xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num

variable {g : ℝ} (hg : 0 < g)

theorem still : NoSpin (body g hg) startQ startV := by
  intro u z
  simp only [Masses.angular,Masses.relative,components,body,Masses.total,startQ,startV,
    xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

theorem rates :
    A (body g hg) startQ startV = 2 ∧ C (body g hg) startQ startV = -1 := by
  simp only [A,C,coeff,area2,x,y,rightGap,body,startQ,startV,
    xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num

theorem energy :
    (body g hg).energyOf startQ startV = 42921/12-g*(6/20+2/51+3/37) := by
  obtain ⟨_,ha,hb,hc⟩ := geometry
  have he {x : Plane} {a : ℝ} (hx : ‖x‖^2 = a^2) (hp : 0 ≤ a) : ‖x‖ = a :=
    le_antisymm (le_of_sq_le_sq hx.le hp) (le_of_sq_le_sq hx.ge (norm_nonneg _))
  unfold d12 at ha
  unfold d23 at hb
  unfold d13 at hc
  rw [Masses.energyOf,Masses.binding,he ha (by norm_num),he hb (by norm_num),he hc (by norm_num)]
  simp only [Masses.spread,Masses.relative,body,Masses.total,startV,
    xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

theorem positive_energy : 0 < (body 1 one_pos).energyOf startQ startV := by
  rw [energy];norm_num

def balance := 42921/12/(6/20+2/51+3/37 : ℝ)
lemma balance_pos : 0 < balance := by unfold balance;norm_num

theorem zero_energy : (body balance balance_pos).energyOf startQ startV = 0 := by
  rw [energy];norm_num [balance]

end Growing

end ThreeBody.Release
