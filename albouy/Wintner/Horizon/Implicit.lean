module

public import Horizon.Quick
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {n k : ℕ} {a : ℝ} {f g : ℝ → ℝ}

lemma Quick.lim (b : Quick k f) : Tendsto f atTop (𝓝 0) := by
  cases k with
  | zero => simpa [Quick] using b
  | succ k =>
    have e := (show Tendsto _ _ _ from b).div_atTop
      ((tendsto_pow_atTop (α:=ℝ) (show k+1≠0 by omega)).comp Real.tendsto_sqrt_atTop)
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Function.comp_apply]
    field_simp

/-- A polynomial correction which gains a half order lifts to all finite orders. -/
lemma bootstrap (b : Tendsto f atTop (𝓝 a)) (h : Quick 1 (fun t => a-f t))
    (step : ∀ g : ℝ → ℝ, Ready (n+1) g → Tendsto g atTop (𝓝 a) →
      ∃ r u, Ready (n+1) r ∧ Quick 1 u ∧ ∀ᶠ t in atTop, r t-f t=(g t-f t)*u t) :
    Ready (n+1) f := by
  have go (k : ℕ) : ∃ g : ℝ → ℝ, Ready (n+1) g ∧ Quick (k+1) (fun t => g t-f t) := by
    induction k with
    | zero => exact ⟨_,ready_const _ a,h⟩
    | succ k gh =>
      obtain ⟨g,r,j⟩ := gh
      have l : Tendsto g atTop (𝓝 a) := by simpa using j.lim.add b
      obtain ⟨z,u,x,y,e⟩ := step g r l
      exact ⟨z,x,(j.succ y).congr (e.mono fun _ h => h.symm)⟩
  obtain ⟨g,⟨p,r⟩,z⟩ := go (2*n+1)
  rw [show 2*n+1+1=2*(n+1) by omega] at z
  refine ⟨p,r.change ?_⟩
  exact (z.tiny.mul (tendsto_const_nhds (x:=(-1:ℝ)))).congr <|
    Eventually.of_forall fun t => by dsimp only; ring

lemma Ready.inverse (r : Ready n f) (l : Tendsto f atTop (𝓝 a)) (z : a≠0) :
    Ready n (fun t => (f t)⁻¹) := by
  cases n with
  | zero => exact ready_zero (l.inv₀ z)
  | succ n =>
    have q : Quick 1 (fun t => a⁻¹-(f t)⁻¹) := by
      refine ((r.rate l).mul ((l.const_mul a).inv₀ (mul_ne_zero z z))).congr ?_
      filter_upwards [l.eventually_ne z] with t ht
      field_simp
    refine bootstrap (l.inv₀ z) q ?_
    intro g v d
    have m := (v.mul r).rate (d.mul l)
    refine ⟨_,_,v.mul ((ready_const _ 2).sub (v.mul r)),
      (m.mul (tendsto_const_nhds (x:=(-1:ℝ)))),?_⟩
    filter_upwards [l.eventually_ne z] with t H
    rw [inv_mul_cancel₀ z]
    field_simp
    ring

lemma Ready.root (r : Ready n f) (l : Tendsto f atTop (𝓝 a)) (z : 0<a) :
    Ready n (fun t => √(f t)) := by
  cases n with
  | zero => exact ready_zero l.sqrt
  | succ n =>
    have za := Real.sqrt_pos.mpr z
    have q : Quick 1 (fun t => √a-√(f t)) := by
      refine ((r.rate l).mul ((l.sqrt.add_const (√a)).inv₀ (by positivity) |>.neg)).congr ?_
      filter_upwards [l.eventually (lt_mem_nhds z)] with t ht
      change 0 < f t at ht
      field_simp
      nlinarith [Real.sq_sqrt z.le,Real.sq_sqrt ht.le]
    refine bootstrap l.sqrt q ?_
    intro g d lg
    have e := d.rate lg
    have u : Quick 1 (fun t => ((√a-√(f t))-(g t-√a))*(2*√a)⁻¹) := by
      refine Quick.mul ?_ tendsto_const_nhds
      simpa only [Quick,mul_sub,sub_zero] using
        (show Tendsto _ _ _ from q).sub (show Tendsto _ _ _ from e)
    refine ⟨_,_,d.add ((r.sub (d.pow 2)).mul (ready_const _ (2*√a)⁻¹)),u,?_⟩
    filter_upwards [l.eventually (lt_mem_nhds z)] with t ht
    change 0 < f t at ht
    field_simp
    nlinarith [Real.sq_sqrt ht.le]

end Horizon
