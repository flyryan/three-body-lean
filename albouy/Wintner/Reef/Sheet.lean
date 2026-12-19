module

public import Reef.Origin
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

open Complex
lemma paint_val (b : ℂ) (p : ℝ[X]) (c u : ℝ) :
    paint b p c u=(p.map ofRealHom).eval (b+(u:ℂ)^2) := by
  induction p using Polynomial.induction_on with
  | C r => rw [paint_C,Polynomial.map_C,eval_C];rfl
  | add p q h j => rw [map_add,Polynomial.map_add,eval_add,Pi.add_apply,Pi.add_apply,h,j]
  | monomial n r h =>
    rw [pow_succ,←mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_X,
      map_mul,paint_X,Pi.mul_apply,Pi.mul_apply,h]
    rfl

lemma paint_factored (b : ℂ) {p : ℝ[X]} (n : p≠0) :
    ∃ (q : ℂ[X]) (m : ℕ), q.eval b ≠ 0 ∧
      ∀ c u, paint b p c u=((u:ℂ)^m)^2*q.eval (b+(u:ℂ)^2) := by
  obtain ⟨q,h,j⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    (Polynomial.map_ne_zero (f:=ofRealHom) n) b
  refine ⟨q,(p.map ofRealHom).rootMultiplicity b,fun e => j (dvd_iff_isRoot.mpr e),?_⟩
  intro c u
  rw [paint_val]
  conv_lhs => rw [h]
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,
    ←pow_mul,Nat.mul_comm,pow_mul]

lemma paint_nonzero (b : ℂ) {p : ℝ[X]} (n : p≠0) : Nonzero (paint b p) := by
  obtain ⟨q,m,d,k⟩ := paint_factored b n
  intro c
  have h : Continuous (fun u : ℝ => q.eval (b+(u:ℂ)^2)) := q.continuous.comp (by fun_prop)
  have v := ((h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).eventually
    (eventually_ne_nhds (by simpa using d))
  filter_upwards [v,self_mem_nhdsWithin] with u i (z : 0<u)
  rw [k]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (ofReal_ne_zero.mpr z.ne'))) i

def root (z : ℂ) : ℂ := z ^ ((2:ℂ)⁻¹)
lemma root_ok (z : ℂ) : (root z)^2=z := by
  rw [root,←Complex.cpow_nat_mul]
  norm_num

/-- A differentiable choice of the square root on one short open ray. -/
lemma paint_root (b : ℂ) {p : ℝ[X]} (n : p≠0) :
    ∃ y : ℝ→ℂ, (∀ c u, paint b p c u=(y u)^2) ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), DifferentiableAt ℝ y u := by
  obtain ⟨q,m,d,k⟩ := paint_factored b n
  let f : ℝ→ℂ := fun u => q.eval (b+(u:ℂ)^2)/q.eval b
  have diff (u : ℝ) : DifferentiableAt ℝ f u := by
    have v : DifferentiableAt ℝ (fun u : ℝ => (u:ℂ)) u := by
      simpa using! (hasDerivAt_id' u).ofReal_comp.differentiableAt
    exact ((q.differentiableAt.restrictScalars ℝ).comp u
      ((v.pow 2).const_add b)).div_const _
  let y := fun u : ℝ => (u:ℂ)^m*root (q.eval b)*root (f u)
  refine ⟨y,?_,?_⟩
  · intro c u
    rw [k]
    simp only [y,mul_pow,root_ok,f]
    field_simp
  · have a := ((diff 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))).eventually
      (isOpen_slitPlane.eventually_mem (x:=f 0) (by simp [f,d]))
    filter_upwards [a] with u j
    have i : DifferentiableAt ℂ root (f u) := differentiableAt_id.cpow_const j
    have v : DifferentiableAt ℝ (fun u : ℝ => (u:ℂ)) u := by
      simpa using! (hasDerivAt_id' u).ofReal_comp.differentiableAt
    exact ((v.pow _).mul_const _).mul ((i.restrictScalars ℝ).comp u (diff u))

end Reef
