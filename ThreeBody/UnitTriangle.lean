module

public import ThreeBody.ParabolicClock
public import ThreeBody.Scalene

/-! # An exact equilateral example and an arbitrarily small zero-spin perturbation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace UnitTriangle
open Scalene (Plane xy)
open Sundman

def masses : Masses := ⟨1,2,5,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def initial : Bodies Plane :=
  (xy 0 0, xy 1 0, xy (1/2) (Real.sqrt 3/2))

/-- At p = 0 this is contraction at rate 4. The added velocities on the
first two bodies are along their common side, with zero net momentum. -/
def launch (p : ℝ) : Bodies Plane :=
  (xy (2*p) 0,xy (-4-p) 0,xy (-2) (-2*Real.sqrt 3))

lemma distances :
    ‖initial.2.1-initial.1‖ = 1 ∧ ‖initial.2.2-initial.2.1‖ = 1 ∧
    ‖initial.2.2-initial.1‖ = 1 := by
  have h (x : Plane) (h : ⟪x,x⟫ = 1) : ‖x‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [norm_nonneg x,h]
  refine ⟨h _ ?_,h _ ?_,h _ ?_⟩ <;>
    simp only [initial,xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  all_goals norm_num
  all_goals nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]

theorem placement : triangle initial ∧ Uniform.equilateral initial := by
  constructor
  · unfold triangle Variational.independent leftGap rightGap
    rw [distances.1,distances.2.1]
    norm_num [initial,xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  simp [Uniform.equilateral,Uniform.d12,Uniform.d23,Uniform.d13,
    distances.1,distances.2.1,distances.2.2]

lemma size : masses.spread initial = 17/8 := by
  norm_num [Masses.spread,Masses.relative,masses,Masses.total,real_inner_self_eq_norm_sq,
    distances.1,distances.2.1,distances.2.2]

theorem energy (p : ℝ) : masses.energyOf initial (launch p) = 8*p+3*p^2 := by
  unfold Masses.energyOf Masses.binding
  rw [distances.1,distances.2.1,distances.2.2]
  simp only [Masses.spread,Masses.relative,masses,Masses.total,launch,xy,
    PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  linarith only [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]

theorem inward (p : ℝ) : masses.inward initial (launch p) = 17/2+2*p := by
  norm_num [Masses.inward,Masses.relative,masses,Masses.total,initial,launch,xy,
    PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  linarith only [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]

theorem spin (p : ℝ) (u z : Plane) : masses.angular initial (launch p) u z = 0 := by
  norm_num [Masses.angular,Masses.relative,masses,Masses.total,components,initial,launch,xy,
    PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  ring

theorem contracts_zero : contracts initial (launch 0) := by
  refine ⟨4,by norm_num,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [leftGap,rightGap,initial,launch,xy]
  ring

theorem perturbed {p : ℝ} (hp : 0 < p) :
    ¬ EventuallyCollides masses initial (launch p) := by
  have he : 0 ≤ masses.energyOf initial (launch p) := by rw [energy]; positivity
  rw [equilateral_iff placement.1 placement.2 he]
  rintro ⟨c,_,hl,hr⟩
  have h₁ := congrArg (fun v : Plane => v 0) hl
  have h₂ := congrArg (fun v : Plane => v 0) hr
  norm_num [leftGap,rightGap,initial,launch,xy] at h₁ h₂
  linarith only [hp,h₁,h₂]

theorem time {T : ℝ} {q v : ℝ → Bodies Plane}
    (h : Total masses T q v) (hq : q 0 = initial) (hv : v 0 = launch 0) : T = 1/6 := by
  have ht := h.parabolic_clock (hq.symm ▸ placement.2) (by rw [hq,hv,energy]; ring)
  rw [hq,size,Sundman.clock,kappa] at ht
  have hw : weight masses = 17/8 := by norm_num [weight,masses,Masses.total]
  rw [hw] at ht
  have hk : 2*(masses.G*masses.total*(17/8)*Real.sqrt (17/8)) =
      4^2 * (17/8) * Real.sqrt (17/8) := by
    norm_num [masses,Masses.total]
    ring
  rw [hk,Real.sqrt_mul (by norm_num),Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)] at ht
  rw [ht]
  field_simp
  ring

theorem exact_launch :
    Collapse masses initial (masses.center (launch 0)) (1/6) (launch 0) := by
  have he : 0 ≤ masses.energyOf initial (launch 0) := by norm_num [energy]
  obtain ⟨T,h⟩ := direct_of_contracts placement.1 placement.2 he contracts_zero
  obtain ⟨q,v,hf,hq,hv⟩ := h.2
  exact (time (of_fall hf) hq hv) ▸ h

end UnitTriangle

end ThreeBody
