module
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Pow

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Clock

abbrev Trace := ℝ → ℝ

def Rate (t : ℝ) (f g : Trace) : Prop :=
  ∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s

end Clock
end
end

/-! # Smooth division on a line

If f vanishes at a, the quotient f(x)/(x−a) extends smoothly there.
For the successive derivatives of the quotient we use the same weighted
equation each time. This also gives the exact derivative at the missing point.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Clock

abbrev Smooth (a : ℝ) (f : Trace) := ContDiffAt ℝ ∞ f a

variable {f g : Trace} {a : ℝ} {n : ℕ}

lemma first_rate (u : Smooth a f) : Rate a f (deriv f) := by
  have h : ContDiffAt ℝ 1 f a := u.of_le (by simp)
  exact (h.eventually (by simp)).mono fun _ v => (v.differentiableAt (by simp)).hasDerivAt

lemma first_smooth (u : Smooth a f) : Smooth a (deriv f) :=
  u.derivWithin (by simp)

lemma rate_zero (r : Rate a f g) : ContDiffAt ℝ 0 f a :=
  contDiffAt_zero.mpr ⟨_,r,fun _ h => (show HasDerivAt f _ _ from h).continuousAt.continuousWithinAt⟩

lemma rate_succ (r : Rate a f g) (u : ContDiffAt ℝ n g a) :
    ContDiffAt ℝ (n+1 : ℕ) f a := by
  rw [Nat.cast_succ]
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (g t),⟨_,r,?_⟩,
      contDiffAt_const.smulRight u⟩
  intro t h
  exact (show HasDerivAt f _ t from h).hasFDerivAt

lemma rate_smooth (r : Rate a f g) (u : Smooth a g) : Smooth a f := by
  apply contDiffAt_infty.mpr
  rintro (_|n)
  · exact rate_zero r
  exact rate_succ r (contDiffAt_infty.mp u n)

namespace Division

/-- In the first equation k is zero. Each differentiation increments k. -/
structure Eqn (a : ℝ) (k : ℕ) (f g : Trace) : Prop where
  cont : ContinuousAt f a
  rhs : Smooth a g
  value : g a = (k+1:ℝ) * f a
  off : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f ((g x-(k+1:ℝ)*f x)/(x-a)) x

variable {k : ℕ}

/-- Multiply the equation by (x−a)^k. The left side becomes one derivative. -/
lemma Eqn.center (e : Eqn a k f g) :
    HasDerivAt f (deriv g a / (k+2:ℝ)) a := by
  have r : ∀ᶠ x in 𝓝[≠] a,
      HasDerivAt (fun y => (y-a)^(k+1)*(f y-f a)) ((x-a)^k*(g x-g a)) x := by
    filter_upwards [e.off,eventually_mem_nhdsWithin] with x h ne
    have hn := sub_ne_zero.mpr (show x ≠ a from ne)
    convert! ((hasDerivAt_id' x).sub_const a |>.fun_pow (k+1)).mul (h.sub_const (f a)) using 1
    rw [e.value]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ _ k]
    field_simp
    ring
  have d : ∀ᶠ x in 𝓝[≠] a,
      HasDerivAt (fun y => (y-a)^(k+2)) ((k+2:ℝ)*(x-a)^(k+1)) x := by
    refine Eventually.of_forall fun x => ?_
    simpa using ((hasDerivAt_id' x).sub_const a).fun_pow (k+2)
  have z : Tendsto (fun x : ℝ => x-a) (𝓝[≠] a) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a
  have hz : Tendsto (fun x => (x-a)^(k+1)*(f x-f a)) (𝓝[≠] a) (𝓝 0) := by
    simpa using (z.pow (k+1)).mul ((e.cont.continuousWithinAt (s := {a}ᶜ)).tendsto.sub_const (f a))
  have ht : Tendsto (fun x => (x-a)^(k+2)) (𝓝[≠] a) (𝓝 0) := by simpa using z.pow (k+2)
  have hv : ∀ᶠ x in 𝓝[≠] a, (k+2:ℝ)*(x-a)^(k+1) ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with x h
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr (show x ≠ a from h)))
  have t := ((first_rate e.rhs).self_of_nhds.tendsto_slope.div_const (k+2:ℝ))
  have t' : Tendsto (fun x => (x-a)^k*(g x-g a)/((k+2:ℝ)*(x-a)^(k+1)))
      (𝓝[≠] a) (𝓝 (deriv g a/(k+2:ℝ))) := by
    apply t.congr'
    filter_upwards [eventually_mem_nhdsWithin] with x h
    have hn := sub_ne_zero.mpr (show x ≠ a from h)
    rw [slope_def_field,pow_succ]
    field_simp
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (HasDerivAt.lhopital_zero_nhdsNE r d hv hz ht t').congr'
  filter_upwards [eventually_mem_nhdsWithin] with x h
  have hn := sub_ne_zero.mpr (show x ≠ a from h)
  rw [slope_def_field,pow_succ _ (k+1)]
  field_simp

lemma Eqn.rate (e : Eqn a k f g) : Rate a f (deriv f) := by
  filter_upwards [eventually_nhdsWithin_iff.mp e.off] with x hx
  by_cases h : x = a
  · subst x
    exact e.center.differentiableAt.hasDerivAt
  exact (hx h).differentiableAt.hasDerivAt

lemma Eqn.shift (e : Eqn a k f g) : Eqn a (k+1) (deriv f) (deriv g) := by
  have hg := (first_rate e.rhs).self_of_nhds
  have c : (k:ℝ)+2 ≠ 0 := by positivity
  have z : deriv g a = ((↑(k+1 : ℕ):ℝ)+1)*deriv f a := by
    rw [e.center.deriv,Nat.cast_succ]
    field_simp
    ring
  refine ⟨?_,first_smooth e.rhs,z,?_⟩
  · rw [continuousAt_iff_punctured_nhds]
    have hh := hg.tendsto_slope.sub
        (e.center.tendsto_slope.const_mul (k+1:ℝ))
    rw [←e.center.deriv,show deriv g a - (k+1:ℝ)*deriv f a = deriv f a by
      rw [Nat.cast_succ] at z
      linarith] at hh
    apply hh.congr'
    filter_upwards [e.off] with x h
    rw [h.deriv,slope_def_field,slope_def_field,e.value]
    ring
  filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e.off)
      |>.filter_mono nhdsWithin_le_nhds,(first_rate e.rhs).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with x hx dg ne
  have n : x ≠ a := ne
  have hn := sub_ne_zero.mpr n
  have df := hx.self_of_nhds n
  have he : deriv f =ᶠ[𝓝 x] fun t => (g t - (k+1:ℝ) * f t)/(t-a) := by
    filter_upwards [hx,isOpen_ne.mem_nhds n] with t ht nt
    exact (ht nt).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! (dg.sub (df.const_mul (k+1:ℝ))).div ((hasDerivAt_id' x).sub_const a) hn using 1
  rw [df.deriv,Nat.cast_succ]
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem Eqn.smooth (e : Eqn a k f g) : Smooth a f := by
  apply contDiffAt_infty.mpr
  intro i
  induction i generalizing f g k with
  | zero => exact rate_zero e.rate
  | succ i ih => exact rate_succ e.rate (ih e.shift)

end Division

/-- A smooth first divided difference, constructed only at the chosen point. -/
theorem divide (h : Smooth a f) :
    ∃ g : Trace, Smooth a g ∧ g a = deriv f a ∧ ∀ x, f x-f a = (x-a)*g x := by
  let g := Function.update (slope f a) a (deriv f a)
  have eq : g a = deriv f a := by simp [g]
  have k : ∀ x, f x-f a = (x-a)*g x := by
    intro x
    by_cases hx : x = a
    · subst x
      simp
    rw [show g x = slope f a x from Function.update_of_ne hx _ _,slope_def_field,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hx)]
  refine ⟨g,Division.Eqn.smooth (g := deriv f) (k := 0) ?_,eq,k⟩
  refine ⟨?_,first_smooth h,by simp [eq],?_⟩
  · rw [continuousAt_iff_punctured_nhds,eq]
    apply (first_rate h).self_of_nhds.tendsto_slope.congr'
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact (Function.update_of_ne (show x ≠ a from hx) _ _).symm
  filter_upwards [(first_rate h).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with x hx ne
  have n : x ≠ a := ne
  have hn := sub_ne_zero.mpr n
  have he : g =ᶠ[𝓝 x] fun t => (f t-f a)/(t-a) := by
    filter_upwards [isOpen_ne.mem_nhds n] with t ht
    simp only [g,Function.update_of_ne ht,slope_def_field]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! (hx.sub_const (f a)).div ((hasDerivAt_id' x).sub_const a) hn using 1
  rw [he.self_of_nhds]
  push_cast
  field_simp
  ring

end Clock
end
end

/-! ## Extracting the cubic parameter at a collision

Write p for physical time as a function of the regular parameter s.
Where the limiting quotient of p(s)−p(b) by (s−b)³ is positive, take
a real cube root of the smooth positive factor and invert a regular function.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Clock

variable {a b L : ℝ} {f g p w : Trace}

lemma factor (n : ℕ) (hf : Smooth b f)
    (h : Tendsto (fun s => f s / (s-b)^n) (𝓝[≠] b) (𝓝 L)) :
    ∃ g : Trace, Smooth b g ∧ g b = L ∧ ∀ s, f s = (s-b)^n * g s := by
  induction n generalizing f with
  | zero =>
    have q : Tendsto f (𝓝[≠] b) (𝓝 L) := by simpa using h
    exact ⟨f,hf,tendsto_nhds_unique
      (hf.continuousAt.continuousWithinAt (s := {b}ᶜ)).tendsto q,by simp⟩
  | succ n ih =>
    have z : Tendsto (fun s : ℝ => s-b) (𝓝[≠] b) (𝓝 0) := by
      simpa using! (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] b ≤ 𝓝 b)).sub_const b
    have h₀ : f b = 0 := by
      apply tendsto_nhds_unique (hf.continuousAt.continuousWithinAt (s := {b}ᶜ)).tendsto
      have v := h.mul (z.pow (n+1))
      rw [zero_pow (Nat.succ_ne_zero n),mul_zero] at v
      refine v.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (show s ≠ b from hs)))
    obtain ⟨u,hu,_,e⟩ := divide hf
    simp only [h₀,sub_zero] at e
    have d : Tendsto (fun s => u s / (s-b)^n) (𝓝[≠] b) (𝓝 L) := by
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have ne := sub_ne_zero.mpr (show s ≠ b from hs)
      rw [e,pow_succ]
      field_simp
    obtain ⟨g,k,y,q⟩ := ih hu d
    exact ⟨g,k,y,fun s => by rw [e,q,pow_succ]; ring⟩

lemma root (hp : Smooth b p) (hL : 0 < L)
    (h : Tendsto (fun s => (p s-p b)/(s-b)^3) (𝓝[≠] b) (𝓝 L)) :
    ∃ k : Trace, Smooth b k ∧ deriv k b ≠ 0 ∧
      ∀ᶠ s in 𝓝 b, (k s)^3 = p s-p b := by
  obtain ⟨g,hg,e,u⟩ := factor 3 (f := fun s => p s-p b) (hp.sub contDiffAt_const) h
  let c := fun s => g s ^ (((3:ℕ):ℝ)⁻¹)
  have h₀ : 0 < g b := e.symm ▸ hL
  have hc : Smooth b c := hg.rpow_const_of_ne h₀.ne'
  refine ⟨fun s => (s-b)*c s,(contDiffAt_id.sub contDiffAt_const).mul hc,?_,?_⟩
  · have hr := ((hasDerivAt_id' b).sub_const b).mul (first_rate hc).self_of_nhds
    change deriv ((fun s => s-b)*c) b ≠ 0
    rw [hr.deriv,sub_self,zero_mul,add_zero,one_mul]
    exact (Real.rpow_pos_of_pos h₀ _).ne'
  filter_upwards [hg.continuousAt.eventually (lt_mem_nhds h₀)] with s hs
  unfold c
  rw [mul_pow,Real.rpow_inv_natCast_pow (le_of_lt hs) (by decide : 3 ≠ (0:ℕ))]
  exact (u s).symm

lemma reverse (hf : Smooth (g a) f) (hd : deriv f (g a) ≠ 0)
    (hg : ∀ᶠ x in 𝓝 a, ContinuousAt g x)
    (he : ∀ᶠ x in 𝓝 a, f (g x) = x) : Smooth a g := by
  have h := first_smooth hf
  have hc := hg.self_of_nhds
  have r : Rate a g (fun x => (deriv f (g x))⁻¹) := by
    filter_upwards [hg,hc.eventually (first_rate hf),
      hc.eventually (h.continuousAt.eventually_ne hd),
      eventually_eventually_nhds.mpr he] with x hx dx nx ex
    exact HasDerivAt.of_local_left_inverse hx dx nx ex
  apply contDiffAt_infty.mpr
  intro n
  induction n with
  | zero => exact rate_zero r
  | succ n ih => exact rate_succ r (((contDiffAt_infty.mp h n).comp a ih).inv hd)

abbrev cube (a u : ℝ) := a + u^3

@[simp] lemma cube_zero (a : ℝ) : cube a 0 = a := by simp [cube]

lemma cube_smooth : Smooth 0 (cube a) :=
  contDiffAt_const.add (contDiffAt_id.pow 3)

lemma regular_root (hw : ∀ᶠ x in 𝓝 a, ContinuousAt w x)
    (hp : Smooth (w a) p) (e : ∀ᶠ x in 𝓝 a, p (w x) = x)
    (hc : deriv p (w a) ≠ 0 ∨
      ∃ L > 0, Tendsto (fun s => (p s-a)/(s-w a)^3) (𝓝[≠] (w a)) (𝓝 L)) :
    Smooth 0 (w ∘ cube a) := by
  rcases hc with h | ⟨L,hL,h⟩
  · exact (show Smooth (cube a 0) w by rw [cube_zero]; exact reverse hp h hw e).comp 0 cube_smooth
  have hc := cube_smooth (a := a)
  obtain ⟨k,hk,h₀,r⟩ := root hp hL (by rwa [e.self_of_nhds])
  have hg : ∀ᶠ u in 𝓝 (0:ℝ), ContinuousAt (w ∘ cube a) u := by
    have ts : Tendsto (cube a) (𝓝 0) (𝓝 a) := by simpa using hc.continuousAt.tendsto
    filter_upwards [ts.eventually hw] with u hu
    exact hu.comp (by unfold cube; fun_prop)
  have dg : (w ∘ cube a) 0 = w a := by simp
  apply reverse (f := k) (by rwa [dg]) (by rwa [dg]) hg
  have ts : Tendsto (cube a) (𝓝 0) (𝓝 a) := by simpa using hc.continuousAt.tendsto
  filter_upwards [ts.eventually e,ts.eventually (hw.self_of_nhds.eventually r)] with u ue ur
  apply (by decide : Odd 3).pow_injective
  change k (w (cube a u)) ^ 3 = u^3
  rw [ur,ue,e.self_of_nhds,cube,add_sub_cancel_left]

end Clock
end
end
