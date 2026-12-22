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

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

/-! ## Reparameterization at an isolated singularity -/
namespace Clock

variable {t : ℝ} {J : Set ℝ} {w d p : Trace}

theorem clock_map {φ : ℝ → ℝ} {x : ℝ} {s : Set ℝ} (hφ : ContinuousOn φ s) (hi : StrictMonoOn φ s)
    (hs : s ∈ 𝓝 x) : map φ (𝓝 x) = 𝓝 (φ x) := by
  refine le_antisymm (hφ.continuousAt hs) ?_
  intro A hA
  have ha : φ ⁻¹' A ∈ 𝓝 x := hA
  obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs ha)
  obtain ⟨a,hla,hax⟩ := exists_between hl
  obtain ⟨b,hxb,hbu⟩ := exists_between hu
  have hab : a ≤ b := (hax.trans hxb).le
  have hm : Icc a b ⊆ s ∩ φ ⁻¹' A := fun _ h => hh ⟨hla.trans_le h.1,h.2.trans_lt hbu⟩
  have hm' := hm.trans inter_subset_left
  have ha' := hm' (left_mem_Icc.mpr hab)
  have hb' := hm' (right_mem_Icc.mpr hab)
  have hx := mem_of_mem_nhds hs
  apply mem_of_superset (Ioo_mem_nhds (hi ha' hx hax) (hi hx hb' hxb))
  rw [←ContinuousOn.image_Ioo_of_strictMonoOn hab (hφ.mono hm') (hi.mono hm')]
  rintro _ ⟨t,ht,rfl⟩
  exact (hm (Ioo_subset_Icc_self ht)).2

/-- A derivative positive away from the middle point suffices. -/
lemma ordered (hj : OrdConnected J) (ht : t ∈ J) (hw : ContinuousOn w J)
    (hd : ∀ u ∈ J, u ≠ t → 0 < d u ∧ HasDerivAt w (d u) u) : StrictMonoOn w J := by
  have one {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (l : x < y)
      (side : y ≤ t ∨ t ≤ x) : w x < w y := by
    have hi : Icc x y ⊆ J := hj.out hx hy
    have r (u) (hu : u ∈ Ioo x y) : 0 < d u ∧ HasDerivAt w (d u) u := by
      apply hd _ (hi (Ioo_subset_Icc_self hu))
      rcases side with a|b
      · exact (hu.2.trans_le a).ne
      · exact (b.trans_lt hu.1).ne'
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (f := w) (f' := d) l (hw.mono hi)
      (fun u h => (r u h).2)
    have hb : 0 < (w y-w x)/(y-x) := (r u hu).1.trans_eq e
    rw [lt_div_iff₀ (sub_pos.mpr l),zero_mul] at hb
    exact sub_pos.mp hb
  intro x hx y hy l
  rcases le_or_gt y t with h|h
  · exact one hx hy l (.inl h)
  rcases le_or_gt t x with k|k
  · exact one hx hy l (.inr k)
  exact (one hx ht k (.inl le_rfl)).trans (one ht hy h (.inr le_rfl))

/-- The parameter w need not have a derivative at t. The inverse p
will be differentiated only off w(t) in this lemma. -/
structure Inverse (w d p : Trace) (t : ℝ) : Prop where
  left : ∀ᶠ x in 𝓝 t, p (w x) = x
  right : ∀ᶠ s in 𝓝 (w t), w (p s) = s
  cont : ContinuousAt p (w t)
  thin : Tendsto p (𝓝[≠] (w t)) (𝓝[≠] t)
  rate : ∀ᶠ s in 𝓝[≠] (w t), HasDerivAt p (d (p s)) s

theorem inverse (hc : ∀ᶠ x in 𝓝 t, ContinuousAt w x)
    (hd : ∀ᶠ x in 𝓝[≠] t, 0 < d x ∧ HasDerivAt w (d x)⁻¹ x) :
    ∃ p, Inverse w d p t := by
  obtain ⟨a,b,hj,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.and (eventually_nhdsWithin_iff.mp hd))
  let I := Ioo a b
  have c : ContinuousOn w I := fun _ hx => (h hx).1.continuousWithinAt
  have m : StrictMonoOn w I := ordered (d := fun x => (d x)⁻¹) ordConnected_Ioo hj c
    (fun _ hx hn => ⟨inv_pos.mpr ((h hx).2 hn).1,((h hx).2 hn).2⟩)
  let p := Function.invFunOn w I
  have p₁ : ∀ x ∈ I, p (w x) = x := fun _ hx => m.injOn.leftInvOn_invFunOn hx
  have near (x : ℝ) (hx : x ∈ I) : I ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have both : ∀ᶠ s in 𝓝 (w t), p s ∈ I ∧ w (p s) = s := by
    rw [←clock_map c m (near _ hj),Filter.eventually_map]
    filter_upwards [near _ hj] with x hx
    rw [p₁ _ hx]
    exact ⟨hx,rfl⟩
  have pc (x : ℝ) (hx : x ∈ I) : ContinuousAt p (w x) := by
    rw [ContinuousAt,p₁ _ hx,←clock_map c m (near _ hx),tendsto_map'_iff]
    exact tendsto_id.congr' (eventually_of_mem (near _ hx) fun _ hy => (p₁ _ hy).symm)
  have hp := pc t hj
  have r : ∀ᶠ s in 𝓝 (w t), w (p s) = s := both.mono fun _ u => u.2
  have z : Tendsto p (𝓝[≠] (w t)) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [ContinuousAt,p₁ _ hj] at hp
      exact hp.mono_left nhdsWithin_le_nhds
    filter_upwards [r.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with s hs hn
    intro he
    exact hn (hs.symm.trans (congrArg w (show p s = t from he)))
  refine ⟨p,eventually_of_mem (near _ hj) (fun _ hx => p₁ _ hx),r,hp,z,?_⟩
  filter_upwards [both.filter_mono nhdsWithin_le_nhds,z.eventually hd,
    (eventually_eventually_nhds.mpr r).filter_mono nhdsWithin_le_nhds] with s hs hb he
  have hs' := pc _ hs.1
  rw [hs.2] at hs'
  simpa only [inv_inv] using
    HasDerivAt.of_local_left_inverse hs' hb.2 (inv_ne_zero hb.1.ne') he

end Clock

end
end

/-! ## Transferring a finite order through local inverses

Only an upper bound on the speed of each inverse is needed. This remains
valid when the inverse has zero speed at the observation.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Clock

def Match (n : ℕ) (a : ℝ) (p q : Trace) : Prop :=
  ∀ i ≤ n, iteratedDeriv i p a = iteratedDeriv i q a

def Flat (n : ℕ) (a : ℝ) (p q : Trace) : Prop :=
  Tendsto (fun x => (p x-q x)/(x-a)^n) (𝓝[≠] a) (𝓝 0)

variable {a : ℝ} {p q w v f g d : Trace} {n : ℕ}

lemma Match.value (h : Match n a p q) : p a = q a := by
  simpa using h 0 (Nat.zero_le _)

lemma Match.next (h : Match (n+1) a p q) : Match n a (deriv p) (deriv q) := by
  intro i hi
  rw [←iteratedDeriv_succ',←iteratedDeriv_succ']
  exact h _ (Nat.succ_le_succ hi)

lemma Flat.mono {m : ℕ} (h : Flat n a p q) (hm : m ≤ n) : Flat m a p q := by
  have id' : Tendsto (fun x : ℝ => x-a) (𝓝[≠] a) (𝓝 0) := by
    simpa using! (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a
  have r := (show Tendsto _ _ _ from h).mul (id'.pow (n-m))
  rw [zero_mul] at r
  refine r.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn := sub_ne_zero.mpr (show x ≠ a from hx)
  rw [show (x-a)^n = (x-a)^(n-m)*(x-a)^m by rw [←pow_add,Nat.sub_add_cancel hm]]
  field_simp

lemma Flat.value (h : Flat n a p q) (hp : ContinuousAt p a) (hq : ContinuousAt q a) :
    p a = q a := by
  have r := h.mono (Nat.zero_le _)
  simp only [Flat,pow_zero,div_one] at r
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hp.sub hq).continuousWithinAt (s := {a}ᶜ)).tendsto r)

-- The leading Taylor coefficient follows by induction and l'Hôpital.
lemma quotient (hp : Smooth a p) (hq : Smooth a q)
    (h : ∀ i<n, iteratedDeriv i p a=iteratedDeriv i q a) :
    Tendsto (fun u : ℝ => (p u-q u)/(u-a)^n) (𝓝[≠] a)
      (𝓝 ((iteratedDeriv n p a-iteratedDeriv n q a)/n.factorial)) := by
  induction n generalizing p q with
  | zero =>
    have hh := (first_rate hp).self_of_nhds.continuousAt.sub (first_rate hq).self_of_nhds.continuousAt
    simpa using! (hh.continuousWithinAt (s:={a}ᶜ)).tendsto
  | succ n ih =>
    have h₀ : p a=q a := by simpa using h 0 (Nat.zero_lt_succ n)
    have hd : ∀ᶠ u in 𝓝[≠] a, HasDerivAt (fun u => p u-q u) (deriv p u-deriv q u) u := by
      filter_upwards [(first_rate hp).filter_mono nhdsWithin_le_nhds,
        (first_rate hq).filter_mono nhdsWithin_le_nhds] with u hu hv
      exact hu.sub hv
    have hu : Tendsto (fun u : ℝ => u-a) (𝓝[≠] a) (𝓝 0) := by
      have hu : Tendsto (fun u : ℝ => u) (𝓝[≠] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using! hu.sub_const a
    have hm (u : ℝ) : HasDerivAt (fun v : ℝ => (v-a)^(n+1)) ((n+1:ℝ)*(u-a)^n) u := by
      simpa using! ((hasDerivAt_id' u).sub_const a).pow (n+1)
    apply HasDerivAt.lhopital_zero_nhdsNE hd (Eventually.of_forall hm)
    · filter_upwards [self_mem_nhdsWithin] with u hne
      exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr (show u≠a from hne)))
    · have hh := (first_rate hp).self_of_nhds.continuousAt.sub (first_rate hq).self_of_nhds.continuousAt
      simpa [h₀] using! (hh.continuousWithinAt (s:={a}ᶜ)).tendsto
    · simpa using hu.pow (n+1)
    have hl := ih (first_smooth hp) (first_smooth hq) (fun i hi => by
      rw [←iteratedDeriv_succ',←iteratedDeriv_succ']; exact h _ (by omega))
    rw [iteratedDeriv_succ',iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    convert! hl.div_const (n+1:ℝ) using 2
    all_goals
      simp only [div_eq_mul_inv,mul_inv]
      ring

lemma order_iff (hp : Smooth a p) (hq : Smooth a q) :
    Match n a p q ↔ Flat n a p q := by
  constructor
  · intro h
    have l := quotient (n := n) hp hq (fun i hi => h i hi.le)
    rwa [h n le_rfl,sub_self,zero_div] at l
  intro h i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have l := quotient (n := i) hp hq (fun j hj => ih j hj (hj.le.trans hi))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp
      (tendsto_nhds_unique l (h.mono hi))).resolve_right (by positivity))

lemma Flat.change (h : Flat n a w v) (hp : Inverse w d p a) (sp : Smooth (w a) p) :
    Flat n (w a) (w ∘ p) (v ∘ p) := by
  have c := (first_rate sp).self_of_nhds.tendsto_slope
  have t := ((show Tendsto _ _ _ from h).comp hp.thin).mul (c.pow n)
  rw [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [hp.thin.eventually eventually_mem_nhdsWithin] with s hs
  have hn := sub_ne_zero.mpr (show p s ≠ a from hs)
  simp only [Function.comp_apply,slope_def_field,hp.left.self_of_nhds,div_pow]
  field_simp

lemma Flat.compose (h : Flat n a f g) (u : Smooth (f a) p)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) : Flat n a (p ∘ f) (p ∘ g) := by
  have g₀ := h.value hf hg
  obtain ⟨K,S,hs,hK⟩ := (show ContDiffAt ℝ 1 p (f a) from u.of_le (by simp)).exists_lipschitzOnWith
  have hh := (show Tendsto _ _ _ from h).norm.const_mul (K:ℝ)
  rw [norm_zero,mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hf.preimage_mem_nhds hs),
    mem_nhdsWithin_of_mem_nhds (hg.preimage_mem_nhds (show S ∈ 𝓝 (g a) by rwa [←g₀]))]
      with s h₁ h₂
  have l := hK.dist_le_mul (f s) h₁ (g s) h₂
  simp only [dist_eq_norm] at l
  simp only [Function.comp_apply,norm_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right l (norm_nonneg _)

lemma Flat.inverse {d' : Trace} (h : Flat n a w v)
    (hw : ContinuousAt w a) (hv : ContinuousAt v a)
    (hp : Inverse w d p a) (hq : Inverse v d' q a)
    (sp : Smooth (w a) p) (sq : Smooth (v a) q) : Match n (w a) p q := by
  have e := h.value hw hv
  rw [←e] at sq
  have w₀ : (w ∘ p) (w a) = w a := hp.right.self_of_nhds
  have t := (h.change hp sp).compose (p := q) (by rwa [w₀])
    ((show ContinuousAt w (p (w a)) by rwa [hp.left.self_of_nhds]).comp hp.cont)
    ((show ContinuousAt v (p (w a)) by rwa [hp.left.self_of_nhds]).comp hp.cont)
  apply (order_iff sp sq).mpr
  have y : Tendsto p (𝓝 (w a)) (𝓝 a) := by
    simpa only [hp.left.self_of_nhds] using hp.cont.tendsto
  have hq' := hq.left
  unfold Flat at t
  have neg := t.neg
  rw [neg_zero] at neg
  apply neg.congr'
  filter_upwards [hp.right.filter_mono nhdsWithin_le_nhds,
    (y.eventually hq').filter_mono nhdsWithin_le_nhds] with s h₁ h₂
  simp only [Function.comp_apply,h₁,h₂,sub_div]
  ring

end Clock
end
end

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

/-! ## A finite test for zeros of a differential equation

Let a real observable and its derivatives be evaluations of a single sequence
in a Noetherian ring. Beyond some fixed order, the next derivative is a linear
combination of the preceding ones with locally bounded coefficients. A
mean-value estimate propagates zeros. No analyticity is required.
-/
namespace Clock
open Metric

/-- On a sufficiently short closed interval centered on the zero,
the largest norm must be at most a strict fraction of itself. -/
theorem small_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y v : ℝ → E} {a C : ℝ} (hc : 0 ≤ C) (ha : y a = 0)
    (hd : ∀ᶠ t in 𝓝 a, HasDerivAt y (v t) t)
    (hb : ∀ᶠ t in 𝓝 a, ‖v t‖ ≤ C * ‖y t‖) :
    ∀ᶠ t in 𝓝 a, y t = 0 := by
  have gap : ∀ᶠ t in 𝓝 a, C * ‖t-a‖ < 1 :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm).eventually
      (gt_mem_nhds (by simp))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hd.and (hb.and gap))
  have hx : a ∈ closedBall a r := mem_closedBall_self hr.le
  have hcont : ContinuousOn (fun t => ‖y t‖) (closedBall a r) := fun t ht =>
    (h ht).1.continuousAt.norm.continuousWithinAt
  obtain ⟨b,ht,hm⟩ := (isCompact_closedBall a r).exists_isMaxOn ⟨a,hx⟩ hcont
  have hz : ‖y b‖ = 0 := by
    have he := (convex_closedBall a r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y) (f' := v) (C := C * ‖y b‖) (fun _ hs => (h hs).1.hasDerivWithinAt)
      (fun _ hs => (h hs).2.1.trans (mul_le_mul_of_nonneg_left (hm hs) hc)) hx ht
    rw [ha,sub_zero,mul_right_comm] at he
    exact le_antisymm (by
      by_contra! hy
      exact (mul_lt_of_lt_one_left hy (h ht).2.2).not_ge he) (norm_nonneg _)
  filter_upwards [closedBall_mem_nhds a hr] with t ht
  exact norm_eq_zero.mp (le_antisymm ((hm ht).trans_eq hz) (norm_nonneg _))

variable {R : Type} [CommRing R] {u : ℕ → R}

/-- This is the only finiteness argument. It precedes the choice of
the evaluation path, so the same order works on every such path. -/
theorem relation [IsNoetherianRing R] (u : ℕ → R) :
    ∃ n : ℕ, u (n+1) ∈ Ideal.span (u '' Iic n) := by
  let I : ℕ →o Ideal R := ⟨fun k => Ideal.span (u '' Iic k),
    fun _ _ h => Ideal.span_mono (image_mono (Iic_subset_Iic.mpr h))⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
  refine ⟨n,show u (n+1) ∈ I n from ?_⟩
  rw [hn (n+1) (Nat.le_succ n)]
  exact Ideal.subset_span ⟨n+1,mem_Iic.mpr le_rfl,rfl⟩

variable {a : ℝ} {p : ℝ → R →+* ℝ} {n : ℕ}

lemma bounded (h : u (n+1) ∈ Ideal.span (u '' Iic n))
    (hc : ∀ b, ContinuousAt (fun t => p t b) a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝 a,
      ‖p t (u (n+1))‖ ≤ C * ‖fun i : Fin (n+1) => p t (u i)‖ := by
  have aux (b : R) (hb : b ∈ Submodule.span R (u '' Iic n)) :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝 a, ‖p t b‖ ≤ C * ‖fun i : Fin (n+1) => p t (u i)‖ := by
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,hj,rfl⟩ := hy
      refine ⟨1,le_rfl,Eventually.of_forall fun t => ?_⟩
      rw [one_mul]
      exact norm_le_pi_norm (fun i : Fin (n+1) => p t (u i)) ⟨j,Nat.lt_succ_of_le hj⟩
    | zero => exact ⟨1,le_rfl,Eventually.of_forall fun t => by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨c,pc,qc⟩ := ix
      obtain ⟨d,pd,qd⟩ := iy
      refine ⟨c+d,by linarith,?_⟩
      filter_upwards [qc,qd] with t hx hy
      rw [map_add,add_mul]
      exact (norm_add_le _ _).trans (add_le_add hx hy)
    | smul r x _ ih =>
      obtain ⟨c,pc,qc⟩ := ih
      have hr : ∀ᶠ t in 𝓝 a, ‖p t r‖ < ‖p a r‖+1 :=
        (hc r).norm.eventually (gt_mem_nhds (lt_add_one _))
      have h1 : 1 ≤ ‖p a r‖+1 := le_add_of_nonneg_left (norm_nonneg _)
      refine ⟨(‖p a r‖+1)*c,one_le_mul_of_one_le_of_one_le h1 pc,?_⟩
      filter_upwards [hr,qc] with t ht he
      rw [smul_eq_mul,map_mul,norm_mul,mul_assoc]
      exact mul_le_mul ht.le he (norm_nonneg _) (zero_le_one.trans h1)
  exact aux _ h

/-- A bound for u (n+1) is enough. No estimate on any higher derivative enters. -/
theorem test (h : u (n+1) ∈ Ideal.span (u '' Iic n))
    (hc : ∀ b, ContinuousAt (fun t => p t b) a)
    (hd : ∀ i ≤ n, ∀ᶠ t in 𝓝 a, HasDerivAt (fun s => p s (u i)) (p t (u (i+1))) t)
    (ha : ∀ i ≤ n, p a (u i) = 0) :
    ∀ᶠ t in 𝓝 a, p t (u 0) = 0 := by
  let Y (t : ℝ) (i : Fin (n+1)) := p t (u i)
  let W (t : ℝ) (i : Fin (n+1)) := p t (u (i.val+1))
  obtain ⟨C,hC,hb⟩ := bounded h hc
  have ho : Y a = 0 := funext (fun i => ha i (Nat.le_of_lt_succ i.isLt))
  have hh : ∀ᶠ t in 𝓝 a, HasDerivAt Y (W t) t :=
    (eventually_all.mpr fun i : Fin (n+1) => hd i (Nat.le_of_lt_succ i.isLt)).mono
      (fun _ ht => hasDerivAt_pi.mpr ht)
  have he : ∀ᶠ t in 𝓝 a, ‖W t‖ ≤ C * ‖Y t‖ := by
    filter_upwards [hb] with t ht
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hC) (norm_nonneg _))).mpr
    intro i
    rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with e | lt
    · unfold W
      rw [e]
      exact ht
    exact (norm_le_pi_norm (Y t) ⟨i.val+1,Nat.succ_lt_succ lt⟩).trans
      (le_mul_of_one_le_left (norm_nonneg _) hC)
  filter_upwards [small_interval (zero_le_one.trans hC) ho hh he] with t ht
  exact congrFun ht 0

end Clock

end
end

/-! ## One bound for a family of observations

Each admitted curve takes values in the same state set Ω, with no topology
assumed on Ω. Only the real-valued coordinates need to be differentiated.
The coefficients of a polynomial rate must be the same on every curve.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Clock

def Decides (R : ℝ → Trace → Prop) (n : ℕ) : Prop :=
  ∀ {b : ℝ} {p q : Trace}, R b p → R b q → Match n b p q → p =ᶠ[𝓝 b] q

namespace Family

variable {Ω : Type} {S : Set (Ω → ℝ)} {a : ℝ}
  {runs : ℝ → (ℝ → Ω) → Prop} {f : Ω → ℝ} {x : ℝ → Ω}

def Output (runs : ℝ → (ℝ → Ω) → Prop) (f : Ω → ℝ) (a : ℝ) (p : Trace) : Prop :=
  ∃ x, runs a x ∧ p = f ∘ x

def Rules (S : Set (Ω → ℝ)) (runs : ℝ → (ℝ → Ω) → Prop) : Prop :=
  ∀ y ∈ S, ∃ z ∈ Algebra.adjoin ℝ S, ∀ {a x}, runs a x → Rate a (y ∘ x) (z ∘ x)

lemma Rules.next (h : Rules S runs) (hy : f ∈ Algebra.adjoin ℝ S) :
    ∃ g ∈ Algebra.adjoin ℝ S, ∀ {a x}, runs a x → Rate a (f ∘ x) (g ∘ x) := by
  let A := Algebra.adjoin ℝ S
  induction hy using Algebra.adjoin_induction with
  | mem _ hs => exact h _ hs
  | algebraMap c => exact ⟨0,A.zero_mem,fun _ => Eventually.of_forall fun t =>
      hasDerivAt_const t c⟩
  | add _ _ _ _ ix iy =>
    obtain ⟨u,p,d⟩ := ix
    obtain ⟨v,q,e⟩ := iy
    exact ⟨u+v,A.add_mem p q,fun k =>
      ((d k).and (e k)).mono fun _ m => m.1.add m.2⟩
  | mul x y hx hy ix iy =>
    obtain ⟨u,p,d⟩ := ix
    obtain ⟨v,q,e⟩ := iy
    exact ⟨u*y+x*v,A.add_mem (A.mul_mem p hy) (A.mul_mem hx q),fun k =>
      ((d k).and (e k)).mono fun _ m => m.1.mul m.2⟩

lemma Rules.smooth (h : Rules S runs) (hf : f ∈ Algebra.adjoin ℝ S) (hx : runs a x) :
    Smooth a (f ∘ x) := by
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing f with
  | zero => exact rate_zero ((h.next hf).choose_spec.2 hx)
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := h.next hf
    exact rate_succ (e hx) (ih hg)

lemma lift {V : Type} {T : Set (V → ℝ)} {q : V → Ω}
    (g : ∀ y ∈ S, y ∘ q ∈ T) (h : f ∈ Algebra.adjoin ℝ S) :
    f ∘ q ∈ Algebra.adjoin ℝ T := by
  induction h using Algebra.adjoin_induction with
  | mem _ hx => exact Algebra.subset_adjoin (g _ hx)
  | algebraMap r => exact (Algebra.adjoin ℝ T).algebraMap_mem r
  | add _ _ _ _ hx hy => exact (Algebra.adjoin ℝ T).add_mem hx hy
  | mul _ _ _ _ hx hy => exact (Algebra.adjoin ℝ T).mul_mem hx hy

/-- The index is chosen in the product ring before the two curves are selected. -/
theorem Rules.uniform (h : Rules S runs) (fin : S.Finite) (hf : f ∈ Algebra.adjoin ℝ S) :
    ∃ n : ℕ, Decides (Output runs f) n := by
  let A := Algebra.adjoin ℝ S
  have step (y : A) : ∃ z : A, ∀ {a x}, runs a x → Rate a (y.val ∘ x) (z.val ∘ x) := by
    obtain ⟨z,hz,r⟩ := h.next y.property
    exact ⟨⟨z,hz⟩,r⟩
  let u : ℕ → A := Nat.rec ⟨f,hf⟩ (fun _ w => (step w).choose)
  have rate {t q} (r : runs t q) (i : ℕ) :
      Rate t ((u i).val ∘ q) ((u (i+1)).val ∘ q) := (step (u i)).choose_spec r
  have derivs {t q} (r : runs t q) (i : ℕ) :
      iteratedDeriv i (f ∘ q) =ᶠ[𝓝 t] (u i).val ∘ q := by
    induction i with
    | zero => rw [iteratedDeriv_zero]; exact EventuallyEq.rfl
    | succ i ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv.trans ((rate r i).mono fun _ d => d.deriv)
  let T : Set (Ω × Ω → ℝ) :=
    (fun v => v ∘ Prod.fst) '' S ∪ (fun v => v ∘ Prod.snd) '' S
  have ft : T.Finite := (fin.image _).union (fin.image _)
  let B := Algebra.adjoin ℝ T
  let _ : Algebra.FiniteType ℝ B := Algebra.FiniteType.adjoin_of_finite ft
  let _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℝ B
  let δ (i : ℕ) : B := ⟨fun p => (u i).val p.1 - (u i).val p.2,
    B.sub_mem (lift (q:=Prod.fst) (fun v hv => Or.inl ⟨v,hv,rfl⟩) (u i).property)
      (lift (q:=Prod.snd) (fun v hv => Or.inr ⟨v,hv,rfl⟩) (u i).property)⟩
  obtain ⟨n,hn⟩ := relation δ
  refine ⟨n,?_⟩
  rintro t _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ he
  let p (s) := (Pi.evalRingHom (fun _ : Ω × Ω => ℝ) (x s,y s)).comp B.val.toRingHom
  have hc (b : B) : ContinuousAt (fun s => p s b) t := by
    obtain ⟨b,hb⟩ := b
    change ContinuousAt (fun s => b (x s,y s)) t
    change b ∈ Algebra.adjoin ℝ T at hb
    induction hb using Algebra.adjoin_induction with
    | mem _ m =>
      rcases m with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
      · exact (h.smooth (Algebra.subset_adjoin hv) hx).continuousAt
      exact (h.smooth (Algebra.subset_adjoin hv) hy).continuousAt
    | algebraMap _ => exact continuousAt_const
    | add _ _ _ _ a b => exact a.add b
    | mul _ _ _ _ a b => exact a.mul b
  have zero (i) (hi : i ≤ n) : p t (δ i) = 0 :=
    sub_eq_zero.mpr ((derivs hx i).self_of_nhds.symm.trans
      ((he i hi).trans (derivs hy i).self_of_nhds))
  have hd (i) (_hi : i ≤ n) :
      ∀ᶠ s in 𝓝 t, HasDerivAt (fun y => p y (δ i)) (p s (δ (i+1))) s :=
    ((rate hx i).and (rate hy i)).mono fun _ v => v.1.sub v.2
  exact (test hn hc hd zero).mono fun _ v => sub_eq_zero.mp v

end Family
end Clock
end
end
