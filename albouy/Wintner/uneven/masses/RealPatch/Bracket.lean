module

public import RealPatch.Transfer
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace RealPatch
open Set Filter Topology

open Polynomial

/-- A sign change around a simple root survives every small perturbation
for which the two endpoint evaluations vary continuously. -/
theorem crossing {Y : Type} [TopologicalSpace Y] {a : Y} {r : ℝ} {f : Y → ℝ[X]}
    (h : ∀ t : ℝ, ContinuousAt (fun y=>(f y).eval t) a)
    (v : (f a).eval r=0) (d : (derivative (f a)).eval r≠0) :
    ∀ᶠ y in 𝓝 a, ∃ t, (f y).eval t=0 := by
  obtain ⟨q,e⟩:=dvd_iff_isRoot.mpr (show IsRoot (f a) r from v)
  have g : q.eval r≠0 := by
    simpa only [e,derivative_mul,derivative_sub,derivative_X,derivative_C,
      sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,
      zero_mul,add_zero] using d
  have z : ∀ᶠ x in 𝓝 r,0<q.eval x*q.eval r :=
    (q.continuous.continuousAt.mul continuousAt_const).eventually_const_lt
      (mul_self_pos.mpr g)
  obtain ⟨s,hs,gs⟩ := (z.filter_mono (nhdsWithin_le_nhds (s:=Iio r)) |>.and
    self_mem_nhdsWithin).exists
  obtain ⟨t,ht,gt⟩ := (z.filter_mono (nhdsWithin_le_nhds (s:=Ioi r)) |>.and
    self_mem_nhdsWithin).exists
  have j : (f a).eval s*q.eval r<0 := by
    rw [e,eval_mul,eval_sub,eval_X,eval_C,mul_assoc]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr gs) hs
  have k : 0<(f a).eval t*q.eval r := by
    rw [e,eval_mul,eval_sub,eval_X,eval_C,mul_assoc]
    exact mul_pos (sub_pos.mpr gt) ht
  have lo : ∀ᶠ y in 𝓝 a,(f y).eval s*q.eval r<0 :=
    ((h s).mul continuousAt_const).eventually_lt_const j
  have hi : ∀ᶠ y in 𝓝 a,0<(f y).eval t*q.eval r :=
    ((h t).mul continuousAt_const).eventually_const_lt k
  filter_upwards [lo,hi] with y a₀ a₁
  obtain ⟨w,z⟩:=intermediate_value_univ₂ (a:=s) (b:=t)
    (f:=(fun t=>(f y).eval t*q.eval r)) (g:=fun _=>0)
    ((f y).continuous.mul continuous_const) continuous_const a₀.le a₁.le
  exact ⟨w,(mul_eq_zero.mp z).resolve_right g⟩

variable {α ι : Type} {l : Ultrafilter α} {x : ι → Pool l} [Finite ι]

theorem specialize (h : AlgebraicIndependent ℚ x)
    (p : (Base x)[X]) {r : Pool l}
    (v : p.eval₂ (Base x).val.toRingHom r=0)
    (d : (derivative p).eval₂ (Base x).val.toRingHom r≠0) :
    ∃ φ : Base x →+* ℝ, ∃ t, p.eval₂ φ t=0 := by
  obtain ⟨w,hw⟩:=inputs x
  obtain ⟨f,k,c,g⟩:=models h hw p
  obtain ⟨u,rfl⟩:=represent r
  have eq:=lift_zero.mp ((g u).1.trans v)
  have nz:=lift_ne (f:=fun a=>(derivative (f (w a))).eval (u a))
    (l:=l) (fun b=>d ((g u).2.symm.trans b))
  obtain ⟨a,ca,va,da⟩:=(c.and (eq.and nz)).exists
  obtain ⟨y,hy,t,ht⟩:=independent.inter_nhds_nonempty (crossing ca va da)
  refine ⟨(shift h hy).toRingHom,t,?_⟩
  rwa [k y hy,eval_map] at ht

end RealPatch
