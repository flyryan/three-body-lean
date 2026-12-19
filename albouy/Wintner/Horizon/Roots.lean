module

public import Horizon.Poles

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

def curve (g : Profile) : ℝ[X] := 1+2*C g.1*X+C g.2*X^2
def tangent (g : Profile) : ℝ[X] := 1+C g.1*X
def mixed (g : Profile) := g.1^2 < g.2

lemma algR (x : ℝ) : algebraMap ℝ ℂ x=(x:ℂ) := rfl

lemma complex_root {g : Profile} (p : mixed g) :
    ∃ z : ℂ, z.im≠0 ∧ aeval z (curve g)=0 := by
  have h : 0<g.2-g.1^2 := sub_pos.mpr p
  have d : 0<g.2 := (sq_nonneg g.1).trans_lt p
  let r := √(g.2-g.1^2)
  have e : (r:ℂ)^2=g.2-(g.1:ℂ)^2 := by
    simpa [r] using congrArg Complex.ofReal (Real.sq_sqrt h.le)
  have hn := (Complex.ofReal_ne_zero.mpr d.ne')
  refine ⟨(-g.1 + (r:ℂ)*Complex.I)/g.2,?_,?_⟩
  · simpa [Complex.div_ofReal_im] using (div_pos (Real.sqrt_pos.mpr h) d).ne'
  · simp only [curve,map_add,map_one,map_mul,map_ofNat,aeval_C,aeval_X,map_pow,
      algR]
    field_simp
    linear_combination (r:ℂ)^2 * Complex.I_sq - e

lemma vanish_linear {x y : ℝ} {z : ℂ} (hz : z.im≠0)
    (e : (x:ℂ)+(y:ℂ)*z=0) : x=0 ∧ y=0 := by
  have a : y*z.im=0 := by simpa using congrArg Complex.im e
  have b := (mul_eq_zero.mp a).resolve_right hz
  exact ⟨by simpa [b] using e,b⟩

lemma curve_unique {z : ℂ} {g h : Profile} (hz : z.im≠0)
    (a : aeval z (curve g)=0) (b : aeval z (curve h)=0) : g=h := by
  simp only [curve,map_add,map_one,map_mul,map_ofNat,aeval_C,aeval_X,map_pow,
    algR] at a b
  have e : z≠0 := by intro e;exact hz (by rw [e];rfl)
  have k : ((↑(2*(g.1-h.1)) : ℂ)+↑(g.2-h.2)*z)*z=0 := by
    push_cast
    linear_combination a-b
  have v := vanish_linear hz ((mul_eq_zero.mp k).resolve_right e)
  exact Prod.ext (by linarith [v.1]) (by linarith [v.2])

lemma tangent_ne {z : ℂ} (hz : z.im≠0) (g : Profile) : aeval z (tangent g) ≠ 0 := by
  intro e
  have h : ((1:ℝ):ℂ)+↑g.1*z=0 := by simpa [tangent] using e
  exact one_ne_zero (vanish_linear hz h).1

end Horizon
