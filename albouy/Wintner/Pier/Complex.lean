module

public import Pier.Factors

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {z : ℂ}
lemma root_test (a : ℝ) (v : z.im≠0) (e : aeval z (curve g)=0) :
    aeval z (axe a)≠0 ∧ aeval z (pin g)≠0 ∧ aeval z (line a g)≠0 := by
  have t : axe a = tangent (-a,0) := by
    simp only [axe,tangent,map_neg]
    ring
  have u : aeval z (axe a)≠0 := t.symm ▸ tangent_ne v _
  have b : aeval z (pin g)≠0 := by
    have k : pin g=curve g-tangent g := by
      simp only [pin,curve,tangent]
      ring
    rw [k,map_sub,e,zero_sub]
    exact neg_ne_zero.mpr (tangent_ne v g)
  refine ⟨u,b,?_⟩
  rw [line,map_sub,map_mul,e,mul_zero,zero_sub,map_mul,map_mul]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by simp) u) b)

lemma detectable (w : mixed g) (a p l b : ℝ) (hp : 0<p) (hl : 0<l) :
    mark a p l b g≠0 := by
  intro h
  obtain ⟨z,hz,s⟩ := complex_root w
  obtain ⟨a₀,b₀,c₀⟩ := root_test a hz s
  have v : aeval z (quad a l g)≠0 := by
    rw [quad,map_add,map_mul,s,mul_zero,zero_add,map_mul,map_mul,map_mul,map_mul,map_mul]
    have r : aeval z (C l)≠0 := by simp [hl.ne']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) r)
      a₀) a₀) a₀) b₀
  have i := congrArg (aeval z) h
  rw [mark,map_sub,map_mul,s,mul_zero,zero_sub,map_zero,neg_eq_zero,map_mul] at i
  replace i := (mul_eq_zero.mp i).resolve_right v
  have w₀ : b=0 := by simpa using i
  rw [mark,w₀,map_zero,zero_mul,sub_zero] at h
  have t : curve g≠0 := by
    intro e
    have o := congrArg (Polynomial.eval 0) e
    simp [curve] at o
  have f : line a g ≠ 0 := fun d => c₀ (by rw [d,map_zero])
  exact mul_ne_zero (mul_ne_zero (by simpa using hp.ne') f) t h

end Pier
