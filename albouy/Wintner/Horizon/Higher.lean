module

public import Horizon.Velocity

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

lemma Head.cancel {f g : ℝ → ℝ} {s : ps} (a : Head f s) (b : Head g s) :
    Head (fun t => f t - g t) 0 := by simpa only [sub_self] using a.sub b

lemma primitive_origin {r : ℕ} (w : 0<r) : primitive r 0=0 := by
  have e := primitive_eq r w 0
  have v := primitive_degree r 0
  rw [natDegree_zero] at v
  rw [show derivative (primitive r 0)=0 from by
    rw [eq_C_of_natDegree_le_zero v,derivative_C],zero_sub,neg_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact C_ne_zero.mpr (by exact_mod_cast w.ne'))

lemma Head.raise_zero {f g : ℝ → ℝ} {r : ℕ} (a : Head f 0) (e : 0<r)
    (d : ∀ᶠ t in atTop, HasDerivAt g (f t/t^r/t) t) (l : Tendsto g atTop (𝓝 0)) :
    Head (fun t => t^r*g t) 0 := by
  intro n
  obtain ⟨p,fp,k⟩ := a n
  have b := fp.raise e d l
  simp only [sub_zero] at b
  refine ⟨_,b,fun i hi => ?_⟩
  rw [map_zero]
  by_cases z : i=0
  · subst i
    have m : Tendsto f atTop (𝓝 0) := by simpa using a.lim
    rw [liftOp,fp.origin m,C_0,zero_add,primitive_origin e,coeff_zero]
  have h : (p i).natDegree < i := by
    refine lt_of_le_of_ne (fp.degree i hi) ?_
    intro j
    have w : (p i).leadingCoeff=0 := by rw [←coeff_natDegree,j,k i hi,map_zero]
    rw [leadingCoeff_eq_zero.mp w,natDegree_zero] at j
    exact z j.symm
  exact coeff_eq_zero_of_natDegree_lt ((primitive_degree _ _).trans_lt h)

lemma Head.raise_one {f g : ℝ → ℝ} (a : Head f 0)
    (d : ∀ᶠ t in atTop, HasDerivAt g (f t/t/t) t) (l : Tendsto g atTop (𝓝 0)) :
    Head (fun t => t*g t) 0 := by
  simpa only [pow_one] using a.raise_zero (r:=1) (by decide) (by simpa only [pow_one]) l

end Horizon
