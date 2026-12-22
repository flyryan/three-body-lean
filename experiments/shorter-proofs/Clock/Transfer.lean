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

/-! ## Reading both ordinary instants and collisions in the same parameter

Set s(t) = y'(t)/2 + C t. Suppose physical time as a function of s belongs
to a family decided by order n. For ordinary time, n+1 derivatives of y
suffice. For the chart t = a + u³, the derivative is 6u² (s(t)−Ct).
Thus 3n+3 derivatives suffice, even when the inverse clock has zero speed.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Clock

def pace (y : Trace) (c : ℝ) : Trace := fun t => deriv y t / 2 + c*t

structure Chart (R : ℝ → Trace → Prop) (y : Trace) (c a : ℝ) : Prop where
  smooth : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ y t
  cont : ∀ᶠ t in 𝓝 a, ContinuousAt (pace y c) t
  regular : Smooth 0 (pace y c ∘ cube a)
  inverse : ∃ p d, Inverse (pace y c) d p a ∧ R (pace y c a) p ∧ Smooth (pace y c a) p

variable {R : ℝ → Trace → Prop} {a c : ℝ} {f g : Trace} {n : ℕ}

lemma Chart.read (hf : Chart R f c a) (hg : Chart R g c a)
    (hd : Decides R n) (he : f a = g a)
    (h : Flat n a (pace f c) (pace g c)) : f =ᶠ[𝓝 a] g := by
  obtain ⟨p,d,hp,rp,sp⟩ := hf.inverse
  obtain ⟨q,l,hq,rq,sq⟩ := hg.inverse
  have u := hf.cont.self_of_nhds
  have v := hg.cont.self_of_nhds
  have e := h.value u v
  have inv := h.inverse u v hp hq sp sq
  have right := hq.right
  rw [←e] at rq right
  have eq := hd rp rq inv
  have same : deriv f =ᶠ[𝓝 a] deriv g := by
    filter_upwards [u.eventually eq,u.eventually right,hp.left] with t x y z
    rw [←x,z] at y
    unfold pace at y
    linarith
  obtain ⟨i,j,ha,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (same.and (hf.smooth.and hg.smooth))
  have eq' : EqOn f g (Ioo i j) := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun _ hx => (hi hx).2.1.differentiableWithinAt)
    (fun _ hx => (hi hx).2.2.differentiableWithinAt)
    (fun _ hx => (hi hx).1) ha he
  exact eventually_of_mem (isOpen_Ioo.mem_nhds ha) (fun _ hx => eq' hx)

lemma Chart.ordinary (hf : Chart R f c a) (h : DifferentiableAt ℝ (deriv f) a) :
    Smooth a (pace f c) ∧ Smooth a f := by
  obtain ⟨p,d,hp,_,sp⟩ := hf.inverse
  have d₁ : DifferentiableAt ℝ (pace f c) a :=
    (h.div_const 2).add ((hasDerivAt_id' a).const_mul c).differentiableAt
  have e := ((first_rate sp).self_of_nhds.comp a d₁.hasDerivAt).deriv
  have x : deriv (p ∘ pace f c) a = 1 :=
    (hasDerivAt_id' a |>.congr_of_eventuallyEq hp.left).deriv
  have h₀ : deriv p (pace f c a) ≠ 0 := by
    intro z
    rw [x,z,zero_mul] at e
    exact one_ne_zero e
  have m := reverse sp h₀ hf.cont hp.left
  have k : deriv f = fun t => 2 * (pace f c t - c*t) := by
    funext t
    unfold pace
    ring
  refine ⟨m,rate_smooth (g := deriv f) (hf.smooth.mono fun _ h => h.hasDerivAt) ?_⟩
  rw [k]
  exact contDiffAt_const.mul (m.sub (contDiffAt_const.mul contDiffAt_id))

theorem Chart.physical (hf : Chart R f c a) (hg : Chart R g c a)
    (hd : Decides R n) (h₁ : DifferentiableAt ℝ (deriv f) a)
    (h₂ : DifferentiableAt ℝ (deriv g) a) (h : Match (n+1) a f g) :
    f =ᶠ[𝓝 a] g := by
  have sf := (hf.ordinary h₁).2
  have sg := (hg.ordinary h₂).2
  have r := (order_iff (first_smooth sf) (first_smooth sg)).mp h.next
  unfold Flat at r
  have l := r.div_const 2
  rw [zero_div] at l
  apply hf.read hg hd h.value
  exact l.congr' (Eventually.of_forall fun t => by unfold pace; ring)

lemma cube_map (a : ℝ) : map (cube a) (𝓝 0) = 𝓝 a := by
  have hs : StrictMono (cube a) :=
    fun _ _ h => add_lt_add_right ((show Odd 3 by decide).strictMono_pow h) _
  have hh := clock_map (φ := cube a)
    (continuous_const.add (continuous_id.pow 3)).continuousOn (hs.strictMonoOn _)
    (univ_mem (f := 𝓝 (0:ℝ)))
  simpa only [cube_zero] using hh

lemma cube_away (a : ℝ) : map (cube a) (𝓝[≠] 0) = 𝓝[≠] a := by
  have he : {(0:ℝ)}ᶜ = cube a ⁻¹' {a}ᶜ := by ext u; simp [cube]
  rw [he,nhdsWithin,map_inf_principal_preimage,cube_map]
  rfl

lemma Chart.rate (hf : Chart R f c a) :
    Rate 0 (f ∘ cube a) (fun u => 6*u^2*(pace f c (cube a u)-c*cube a u)) := by
  have t : Tendsto (cube a) (𝓝 0) (𝓝 a) := (cube_map a).le
  filter_upwards [t.eventually hf.smooth] with u hu
  have e : HasDerivAt (cube a) (3*u^2) u := by
    simpa using (hasDerivAt_pow 3 u).const_add a
  convert! hu.hasDerivAt.comp u e using 1
  unfold pace
  ring

lemma Chart.cubic (hf : Chart R f c a) : Smooth 0 (f ∘ cube a) :=
  rate_smooth hf.rate ((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul
    (hf.regular.sub (contDiffAt_const.mul cube_smooth)))

theorem Chart.universal (hf : Chart R f c a) (hg : Chart R g c a)
    (hd : Decides R n) (h : Match (3*n+3) 0 (f ∘ cube a) (g ∘ cube a)) :
    f =ᶠ[𝓝 a] g := by
  have e : f a = g a := by simpa using h.value
  apply hf.read hg hd e
  have r := (order_iff (first_smooth hf.cubic) (first_smooth hg.cubic)).mp
    (Match.next (n := 3*n+2) h)
  unfold Flat at *
  have l := r.div_const 6
  rw [zero_div] at l
  rw [←cube_away a,tendsto_map'_iff]
  refine l.congr' ?_
  filter_upwards [hf.rate.filter_mono nhdsWithin_le_nhds,
    hg.rate.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hv hn
  have ne : u ≠ 0 := hn
  simp only [hu.deriv,hv.deriv,Function.comp_apply,sub_zero,cube,add_sub_cancel_left,
    pow_add,pow_mul]
  field_simp
  ring

/-- A cluster of equal values forces every leading Taylor coefficient
of the difference to vanish. The center need not be one of the samples. -/
lemma cluster (sf : Smooth a f) (sg : Smooth a g)
    (h : ∃ᶠ u in 𝓝[≠] a, f u = g u) : Match n a f g := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have l := quotient (n := i) sf sg (fun j hj => ih j hj (hj.le.trans hi))
    by_contra bad
    have z := div_ne_zero (sub_ne_zero.mpr bad)
      (show (i.factorial:ℝ) ≠ 0 by positivity)
    apply h
    filter_upwards [l.eventually_ne z] with u hu
    intro e
    apply hu
    rw [e,sub_self,zero_div]

theorem Chart.compare (hf : Chart R f c a) (hg : Chart R g c a)
    (order : ∃ n, Decides R n) (h : ∃ᶠ x in 𝓝[≠] a, f x = g x) :
    f =ᶠ[𝓝 a] g := by
  obtain ⟨n,hd⟩ := order
  rw [←cube_away a,frequently_map] at h
  exact hf.universal hg hd (cluster hf.cubic hg.cubic h)

end Clock
end
end

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

/-! ## Polynomial derivatives after a change of parameter -/
namespace Clock

variable {a : ℝ} {f g d p w : Trace} {S : Set Trace}

lemma removable {t : ℝ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (hd : ∀ᶠ s in 𝓝[≠] t, HasDerivAt f (g s) s) : HasDerivAt f (g t) t := by
  let D := {s | HasDerivAt f (g s) s}
  have hh : DifferentiableOn ℝ f D := fun _ h =>
    (show HasDerivAt f _ _ from h).differentiableAt.differentiableWithinAt
  have hl : Tendsto (fun s => deriv f s) (𝓝[≠] t) (𝓝 (g t)) :=
    hg.continuousWithinAt.tendsto.congr' (hd.mono fun _ hs => hs.deriv.symm)
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv hh hf.continuousWithinAt
    (hd.filter_mono (nhdsGT_le_nhdsNE t)) (hl.mono_left (nhdsGT_le_nhdsNE t))
  have hℓ := hasDerivWithinAt_Iic_of_tendsto_deriv hh hf.continuousWithinAt
    (hd.filter_mono (nhdsLT_le_nhdsNE t)) (hl.mono_left (nhdsLT_le_nhdsNE t))
  exact (hℓ.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

/-- A rate may be known only away from the observation, where the clock
is regular. We only ask that the function and the scaled rate be continuous
at the observation itself. -/
def Scaled (a : ℝ) (d f g : Trace) : Prop :=
  ∀ᶠ t in 𝓝[≠] a, ∃ v : ℝ, HasDerivAt f v t ∧ d t * v = g t

lemma Scaled.recover (h : Scaled a d f g) (hi : Inverse w d p a)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    Rate (w a) (f ∘ p) (g ∘ p) := by
  have e : ∀ᶠ s in 𝓝[≠] (w a), HasDerivAt (f ∘ p) (g (p s)) s := by
    filter_upwards [hi.rate,hi.thin.eventually h] with s hs ht
    obtain ⟨v,hv,x⟩ := ht
    rw [←x,mul_comm]
    exact hv.comp s hs
  have this : HasDerivAt (f ∘ p) ((g ∘ p) (w a)) (w a) :=
    removable (f := f ∘ p) (g := g ∘ p)
      ((show ContinuousAt f (p (w a)) by rwa [hi.left.self_of_nhds]).comp hi.cont)
      ((show ContinuousAt g (p (w a)) by rwa [hi.left.self_of_nhds]).comp hi.cont) e
  filter_upwards [eventually_nhdsWithin_iff.mp e] with s hs
  rcases eq_or_ne s (w a) with rfl | ne
  · exact this
  exact hs ne

end Clock

end
end

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

/-! ## Newtonian motions and their maximal intervals -/

namespace ThreeBody

structure Masses where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  G : ℝ
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  grav : 0 < G

abbrev Bodies.{u_2} (E : Type u_2) := E × E × E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def leftGap (Q : Bodies E) := Q.2.1 - Q.1

def rightGap (Q : Bodies E) := Q.2.2 - Q.2.1

omit [InnerProductSpace ℝ E] in
lemma gap_sum (Q : Bodies E) : leftGap Q + rightGap Q = Q.2.2 - Q.1 := by
  unfold leftGap rightGap
  abel

namespace Gaps

def regular (u w : E) : Prop := 0 < ‖u‖ ∧ 0 < ‖w‖ ∧ 0 < ‖u+w‖

end Gaps

def pull (u : E) := (‖u‖^3)⁻¹ • u

namespace Masses

variable (M : Masses)

def total := M.m₁ + M.m₂ + M.m₃

lemma total_pos : 0 < M.total := add_pos (add_pos M.h₁ M.h₂) M.h₃

def center (Q : Bodies E) :=
  M.total⁻¹ • (M.m₁ • Q.1 + M.m₂ • Q.2.1 + M.m₃ • Q.2.2)

/-- Newtonian acceleration of each labeled body. In the applications below
the three pair distances are positive everywhere on the open time interval. -/
def accel (Q : Bodies E) : Bodies E :=
  (M.G • (M.m₂ • pull (Q.2.1-Q.1) + M.m₃ • pull (Q.2.2-Q.1)),
   M.G • (M.m₃ • pull (Q.2.2-Q.2.1) - M.m₁ • pull (Q.2.1-Q.1)),
   M.G • (-(M.m₁ • pull (Q.2.2-Q.1)) - M.m₂ • pull (Q.2.2-Q.2.1)))

/-- Centered mass inner product expressed in pair differences. -/
def relative (Q V : Bodies E) :=
  M.m₁*M.m₂/M.total * ⟪Q.2.1-Q.1,V.2.1-V.1⟫ +
  M.m₂*M.m₃/M.total * ⟪Q.2.2-Q.2.1,V.2.2-V.2.1⟫ +
  M.m₁*M.m₃/M.total * ⟪Q.2.2-Q.1,V.2.2-V.1⟫

def spread (Q : Bodies E) := M.relative Q Q

def binding (Q : Bodies E) :=
  M.G*M.m₁*M.m₂/‖Q.2.1-Q.1‖ + M.G*M.m₂*M.m₃/‖Q.2.2-Q.2.1‖ +
    M.G*M.m₁*M.m₃/‖Q.2.2-Q.1‖

def energyOf (Q V : Bodies E) := M.spread V/2 - M.binding Q

end Masses

def components (Q : Bodies E) (u : E) : Bodies ℝ :=
  (⟪Q.1,u⟫,⟪Q.2.1,u⟫,⟪Q.2.2,u⟫)

def Masses.angular (M : Masses) (Q V : Bodies E) (u z : E) :=
  M.relative (components Q u) (components V z) -
  M.relative (components V u) (components Q z)

namespace Sundman

variable {t : ℝ} {q : ℝ → Bodies E}

def ordinary (Q : Bodies E) := Gaps.regular (leftGap Q) (rightGap Q)

omit [InnerProductSpace ℝ E] in
lemma ordinary_near (hq : ContinuousAt q t) (ht : ordinary (q t)) :
    ∀ᶠ s in 𝓝 t, ordinary (q s) := by
  have a := hq.snd.fst.sub hq.fst
  have b := hq.snd.snd.sub hq.snd.fst
  filter_upwards [a.norm.eventually (lt_mem_nhds ht.1),b.norm.eventually (lt_mem_nhds ht.2.1),
    (a.add b).norm.eventually (lt_mem_nhds ht.2.2)] with s ha hb hc
  exact ⟨ha,hb,hc⟩

end Sundman

end ThreeBody

namespace ThreeBody.Space

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma dot3 (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp
  ring

abbrev Triple3 := Bodies E

def diag (x : E) : Triple3 := (x,x,x)

/-! ## Physical time, including binary collisions -/

def unitEdge (x : E) := ‖x‖⁻¹ • x

/-- No impulse on the remaining body. The directed separation has one unit
limit from both sides. Normalizing the zero vector returns the zero vector. -/
def Crossing (edge third : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ third t ∧
    ∃ d, ‖d‖ = 1 ∧ Tendsto (fun s => unitEdge (edge s)) (𝓝[≠] t) (𝓝 d)

/-- Local laws for a position curve, with internal energy e. At a binary
collision require differentiability of the center and the outside body,
and a common limiting direction. No lift, time change, speed at contact,
or assumption of an isolated collision occurs here. -/
structure Physical (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) : Prop where
  apart : 0 < M.spread (f t)
  cont : ContinuousAt f t
  center : DifferentiableAt ℝ (fun s => M.center (f s)) t
  regular : Sundman.ordinary (f t) →
    M.energyOf (f t) (deriv f t) = e ∧
    DifferentiableAt ℝ f t ∧ HasDerivAt (deriv f) (M.accel (f t)) t
  first : (f t).1 = (f t).2.1 →
    Crossing (fun s => (f s).2.1 - (f s).1) (fun s => (f s).2.2) t
  second : (f t).2.1 = (f t).2.2 →
    Crossing (fun s => (f s).2.2 - (f s).2.1) (fun s => (f s).1) t
  last : (f t).2.2 = (f t).1 →
    Crossing (fun s => (f s).1 - (f s).2.2) (fun s => (f s).2.1) t

structure Flight (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  isOpen : IsOpen D
  interval : IsPreconnected D
  origin : 0 ∈ D
  laws : ∀ t ∈ D, Physical M e f t

lemma ordinary_edges (q : Triple3) : Sundman.ordinary q ↔
    q.2.1 - q.1 ≠ 0 ∧ q.2.2 - q.2.1 ≠ 0 ∧ q.1 - q.2.2 ≠ 0 := by
  have he : leftGap q + rightGap q = -(q.1-q.2.2) := by unfold leftGap rightGap; abel
  rw [Sundman.ordinary,Gaps.regular,he,norm_neg]
  simp only [norm_pos_iff,leftGap,rightGap]

def Arrival (f : ℝ → Triple3) (D : Set ℝ) (x y : E) : Prop :=
  (BddAbove D → Tendsto f (𝓝[<] (sSup D)) (𝓝 (diag (x + sSup D • y)))) ∧
  (BddBelow D → Tendsto f (𝓝[>] (sInf D)) (𝓝 (diag (x + sInf D • y))))

def LocallyFinite (f : ℝ → Triple3) (D : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, {t ∈ Icc a b | ¬ Sundman.ordinary (f t)}.Finite

/-- A solution in physical time for all three bodies, including the
positions at binary collisions. The values of f outside D do not matter. -/
structure MaximalFlight (M : Masses) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  flight : Flight M (M.energyOf Q V) D f
  position : f 0 = Q
  velocity : HasDerivAt f V 0
  finite : LocallyFinite f D
  ends : Arrival f D (M.center Q) (M.center V)
  all : ∀ x y : E, M.angular Q V x y ≠ 0 → D = univ
  longest : ∀ e D' g, Flight M e D' g → g 0 = Q → HasDerivAt g V 0 →
    D' ⊆ D ∧ EqOn f g D'

namespace Flight

variable {M : Masses} {t e : ℝ} {D : Set ℝ} {f : ℝ → Triple3} (A : Flight M e D f)
include A

lemma near (ht : t ∈ D) : ∀ᶠ s in 𝓝 t, Physical M e f s :=
  eventually_of_mem (A.isOpen.mem_nhds ht) A.laws

end Flight

end ThreeBody.Space

/-! ## Continuity of the spectator velocity -/
namespace Clock

/-- The acceleration is bounded only off the observation. -/
lemma velocity {a : ℝ} {x v q : Trace}
    (hx : Rate a x v) (hv : ∀ᶠ y in 𝓝[≠] a, HasDerivAt v (q y) y)
    (hc : ContinuousAt q a) : ContinuousAt v a := by
  let C := ‖q a‖ + 1
  have pc : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
  have hb : ∀ᶠ y in 𝓝 a, ‖q y‖ < C := hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨l,r,ha,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hx.and (hb.and (eventually_nhdsWithin_iff.mp hv)))
  have mvt {i j} (hi : i ∈ Ioo l r) (hj : j ∈ Ioo l r) (hij : i < j) :
      ∃ u ∈ Ioo i j, v u = slope x i j := by
    have hs : Icc i j ⊆ Ioo l r :=
      fun _ ht => ⟨hi.1.trans_le ht.1,ht.2.trans_lt hj.2⟩
    rw [slope_def_field]
    exact exists_hasDerivAt_eq_slope x v hij
      (fun _ ht => (h (hs ht)).1.continuousAt.continuousWithinAt)
      (fun _ ht => (h (hs (Ioo_subset_Icc_self ht))).1)
  have diff {i j} (hi : i ∈ Ioo l r) (hj : j ∈ Ioo l r) (hij : i ≤ j)
      (side : j < a ∨ a < i) : ‖v j-v i‖ ≤ C * ‖j-i‖ := by
    have hs : Icc i j ⊆ Ioo l r :=
      fun _ ht => ⟨hi.1.trans_le ht.1,ht.2.trans_lt hj.2⟩
    refine (convex_Icc i j).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := q) ?_
      (fun _ ht => (h (hs ht)).2.1.le) (left_mem_Icc.mpr hij) (right_mem_Icc.mpr hij)
    intro t ht
    have hn : t ≠ a := by rcases side with h|h <;> have := ht.1 <;> have := ht.2 <;> linarith
    exact ((h (hs ht)).2.2 hn).hasDerivWithinAt
  have bound : ∀ᶠ t in 𝓝[≠] a, ‖v t - slope x a t‖ ≤ C * ‖t-a‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha),
      eventually_mem_nhdsWithin] with t ht hn
    rcases lt_or_gt_of_ne (show t ≠ a from hn) with lt|lt
    · obtain ⟨u,hu,he⟩ := mvt ht ha lt
      rw [slope_comm,←he,norm_sub_rev,norm_sub_rev t]
      refine (diff ht ⟨ht.1.trans hu.1,hu.2.trans ha.2⟩ hu.1.le (.inl hu.2)).trans ?_
      apply mul_le_mul_of_nonneg_left _ pc
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu.1),abs_of_pos (sub_pos.mpr lt)]
      linarith [hu.2]
    obtain ⟨u,hu,he⟩ := mvt ha ht lt
    rw [←he]
    refine (diff ⟨ha.1.trans hu.1,hu.2.trans ht.2⟩ ht hu.2.le (.inr hu.1)).trans ?_
    apply mul_le_mul_of_nonneg_left _ pc
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu.2),abs_of_pos (sub_pos.mpr lt)]
    linarith [hu.1]
  have hh : Tendsto (fun t => C * ‖t-a‖) (𝓝[≠] a) (𝓝 0) := by
    have e : Tendsto (fun t : ℝ => t-a) (𝓝[≠] a) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a)
    simpa using e.norm.const_mul C
  have hz : Tendsto (fun t => v t - slope x a t) (𝓝[≠] a) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) bound hh)
  rw [continuousAt_iff_punctured_nhds]
  simpa using hz.add (hasDerivAt_iff_tendsto_slope.mp hx.self_of_nhds)

end Clock

/-! ## One isolated pair

A is the spectator. Use X = C − B and Y = A − (b B + c C)/(b+c).
At a contact of B and C, only the limiting direction D of X is needed.
There is no change of spatial or time units. -/
namespace ThreeBody.Space.Binary
open Clock

abbrev Vector := ℝ → E

structure Path where
  M : Masses
  e : ℝ
  X : Vector
  Y : Vector
  D : E

namespace Path
variable (P : Path)

def pair := P.M.m₂ + P.M.m₃
def b := P.M.m₂/P.pair
def c := P.M.m₃/P.pair
def μ := P.M.m₂*P.M.m₃/P.pair
def ν := P.M.m₁*P.pair/P.M.total
def k := P.M.G*P.pair

lemma pair_pos : 0 < P.pair := add_pos P.M.h₂ P.M.h₃
lemma μ_pos : 0 < P.μ := div_pos (mul_pos P.M.h₂ P.M.h₃) P.pair_pos
lemma k_pos : 0 < P.k := mul_pos P.M.grav P.pair_pos

def R (t : ℝ) := P.Y t + P.c • P.X t
def S (t : ℝ) := P.Y t - P.b • P.X t
def r (t : ℝ) := ‖P.X t‖
def u (t : ℝ) := ‖P.R t‖⁻¹
def z (t : ℝ) := ‖P.S t‖⁻¹

def v := deriv P.X
def w := deriv P.Y
def F (t : ℝ) := (P.M.G*P.M.m₁) • (P.z t^3 • P.S t - P.u t^3 • P.R t)
def Q (t : ℝ) := (-P.M.G*P.M.total) •
  ((P.b*P.u t^3) • P.R t + (P.c*P.z t^3) • P.S t)
def U (t : ℝ) := P.M.G*P.M.m₁*(P.M.m₂*P.u t+P.M.m₃*P.z t)
def h (t : ℝ) := (P.e+P.U t-P.ν*‖P.w t‖^2/2)/P.μ

def H (t : ℝ) := ⟪P.X t,P.v t⟫
def p (t : ℝ) := P.r t • P.v t
def axis (t : ℝ) := if P.X t = 0 then P.D else unitEdge (P.X t)
/-- The extra vector makes r p' − H p independent of p.
Here the prime denotes differentiation in the time with dt/ds = r. -/
def T (t : ℝ) :=
  if P.X t = 0 then P.k • P.D else P.H t • P.v t - P.k • P.axis t
def I (t : ℝ) := P.μ * ‖P.X t‖^2 + P.ν * ‖P.Y t‖^2
def J (t : ℝ) := P.μ * P.H t + P.ν * ⟪P.Y t,P.w t⟫

/-- The parameter is half the derivative of inertia plus C times physical time.
The speed of physical time with respect to this parameter is r times scale. -/
def scale (C t : ℝ) := (P.μ*P.k + P.r t*(C+2*P.e+P.U t))⁻¹
def speed (C t : ℝ) := P.r t * P.scale C t

structure Ordinary (t : ℝ) : Prop where
  first : P.X t ≠ 0
  second : P.R t ≠ 0
  third : P.S t ≠ 0
  x : HasDerivAt P.X (P.v t) t
  y : HasDerivAt P.Y (P.w t) t
  inner : HasDerivAt P.v ((-P.k*(P.r t)⁻¹^3) • P.X t + P.F t) t
  outer : HasDerivAt P.w (P.Q t) t
  energy : ‖P.v t‖^2 = 2*P.h t + 2*P.k*(P.r t)⁻¹

structure Through (a : ℝ) : Prop where
  x : ContinuousAt P.X a
  y : DifferentiableAt ℝ P.Y a
  second : P.R a ≠ 0
  third : P.S a ≠ 0
  regular : P.X a ≠ 0 → P.Ordinary a
  near : ∀ᶠ t in 𝓝[≠] a, P.Ordinary t
  face : P.X a = 0 → Tendsto (fun t => unitEdge (P.X t)) (𝓝[≠] a) (𝓝 P.D)

variable {P} {a t : ℝ}

lemma Ordinary.pos (o : P.Ordinary t) : 0 < P.r t := norm_pos_iff.mpr o.first

lemma Through.y_rate (h : P.Through a) : ∀ᶠ t in 𝓝 a, HasDerivAt P.Y (P.w t) t := by
  filter_upwards [eventually_nhdsWithin_iff.mp h.near] with t ht
  rcases eq_or_ne t a with rfl|e
  · exact h.y.hasDerivAt
  exact (ht e).y

lemma Through.data (h : P.Through a) :
    ContinuousAt P.R a ∧ ContinuousAt P.S a ∧
      ContinuousAt P.u a ∧ ContinuousAt P.z a := by
  have hr : ContinuousAt P.R a := h.y.continuousAt.add (h.x.const_smul P.c)
  have hs : ContinuousAt P.S a := h.y.continuousAt.sub (h.x.const_smul P.b)
  exact ⟨hr,hs,hr.norm.inv₀ (norm_ne_zero_iff.mpr h.second),
    hs.norm.inv₀ (norm_ne_zero_iff.mpr h.third)⟩

lemma Through.Q (h : P.Through a) : ContinuousAt P.Q a := by
  obtain ⟨hr,hs,hu,hz⟩ := h.data
  exact (((continuousAt_const.mul (hu.pow 3)).smul hr).add
    ((continuousAt_const.mul (hz.pow 3)).smul hs)).const_smul (-P.M.G*P.M.total)

lemma Through.F (h : P.Through a) : ContinuousAt P.F a := by
  obtain ⟨hr,hs,hu,hz⟩ := h.data
  exact (((hz.pow 3).smul hs).sub ((hu.pow 3).smul hr)).const_smul (P.M.G*P.M.m₁)

lemma Through.w (h : P.Through a) : ContinuousAt P.w a := by
  have coord (i : Fin 3) : ContinuousAt (fun s => P.w s i) a := by
    let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
    refine Clock.velocity (x := fun s => P.Y s i) (q := fun s => P.Q s i) ?_ ?_
      (π.continuous.continuousAt.comp h.Q)
    · exact h.y_rate.mono fun s hs => π.hasFDerivAt.comp_hasDerivAt s hs
    exact h.near.mono fun s hs => π.hasFDerivAt.comp_hasDerivAt s hs.outer
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp (continuousAt_pi.mpr coord)

lemma Through.U (h : P.Through a) : ContinuousAt P.U a :=
  continuousAt_const.mul ((continuousAt_const.mul h.data.2.2.1).add
    (continuousAt_const.mul h.data.2.2.2))

lemma Through.energy (h : P.Through a) : ContinuousAt P.h a :=
  ((continuousAt_const.add h.U).sub
    ((continuousAt_const.mul (h.w.norm.pow 2)).div_const _)).div_const _

end Path
end ThreeBody.Space.Binary

/-! ## Radial and vector equations -/

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

lemma length_rate {X : Vector} {v : E} (hx : HasDerivAt X v t) (hn : X t ≠ 0) :
    HasDerivAt (fun s => ‖X s‖) (‖X t‖⁻¹ * ⟪X t,v⟫) t := by
  have hr := norm_pos_iff.mpr hn
  have h := hx.norm_sq.sqrt (sq_pos_of_pos hr).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert! h using 1
  field_simp

lemma reciprocal_rate {X : Vector} {v : E} (hx : HasDerivAt X v t) (hn : X t ≠ 0) :
    HasDerivAt (fun s => ‖X s‖⁻¹) (-(‖X t‖⁻¹)^3 * ⟪X t,v⟫) t := by
  convert! (length_rate hx hn).inv (norm_ne_zero_iff.mpr hn) using 1
  rw [div_eq_mul_inv,← inv_pow]
  ring

lemma Ordinary.axis (o : P.Ordinary t) : P.axis t = (P.r t)⁻¹ • P.X t :=
  ite_eq_right o.first

lemma Ordinary.axis_rate (o : P.Ordinary t) :
    HasDerivAt P.axis ((P.r t)⁻¹ • P.v t + (-(P.r t)⁻¹^3 * P.H t) • P.X t) t := by
  refine ((reciprocal_rate o.x o.first).smul o.x).congr_of_eventuallyEq ?_
  exact (o.x.continuousAt.eventually_ne o.first).mono fun _ hn => ite_eq_right hn

lemma Ordinary.radial (o : P.Ordinary t) :
    HasDerivAt P.r ((P.r t)⁻¹*P.H t) t :=
  length_rate o.x o.first

lemma Ordinary.r_energy (o : P.Ordinary t) :
    P.r t * ‖P.v t‖^2 = 2*(P.k + P.r t*P.h t) := by
  rw [o.energy]
  have h := o.pos
  field_simp
  ring

lemma Ordinary.run (o : P.Ordinary t) :
    HasDerivAt P.H (‖P.v t‖^2 - P.k*(P.r t)⁻¹ + ⟪P.X t,P.F t⟫) t := by
  have hd := o.x.inner ℝ o.inner
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hd
  have hr := o.pos
  have he : -P.k*(P.r t)⁻¹^3*‖P.X t‖^2 = -P.k*(P.r t)⁻¹ := by
    change -P.k*(P.r t)⁻¹^3*P.r t^2 = _
    field_simp
  rw [he] at hd
  convert! hd using 1
  ring

lemma Ordinary.H_rate (o : P.Ordinary t) :
    HasDerivAt P.H (2*P.h t+P.k*(P.r t)⁻¹+⟪P.X t,P.F t⟫) t := by
  convert! o.run using 1
  rw [o.energy]
  ring

lemma Ordinary.T (o : P.Ordinary t) :
    P.T t = P.H t • P.v t - P.k • P.axis t := ite_eq_right o.first

/-- No inverse power of r occurs after the leading radial terms cancel. -/
lemma Ordinary.T_rate (o : P.Ordinary t) :
    HasDerivAt P.T ((2*P.h t+⟪P.X t,P.F t⟫) • P.v t + P.H t • P.F t) t := by
  have h := (o.H_rate.smul o.inner).sub (o.axis_rate.const_smul P.k)
  have e : P.T =ᶠ[𝓝 t] fun s => P.H s • P.v s - P.k • P.axis s :=
    (o.x.continuousAt.eventually_ne o.first).mono fun _ hn => ite_eq_right hn
  convert! h.congr_of_eventuallyEq e using 1
  module

lemma Ordinary.p_rate (o : P.Ordinary t) :
    HasDerivAt P.p ((P.r t)⁻¹ • (P.T t + P.r t^2 • P.F t)) t := by
  have he : P.r t * (-P.k*(P.r t)⁻¹^3) = -P.k*(P.r t)⁻¹^2 := by
    have hr := o.pos
    field_simp
  have h := o.radial.smul o.inner
  rw [smul_add,smul_smul,he] at h
  have hf : P.r t • P.F t = (P.r t)⁻¹ • (P.r t^2 • P.F t) := by
    have hr := o.pos
    rw [smul_smul,show (P.r t)⁻¹ * P.r t^2 = P.r t by field_simp]
  rw [hf] at h
  convert! h using 1
  rw [o.T,o.axis]
  module

end ThreeBody.Space.Binary.Path

/-! ## The matching limits -/

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

lemma Through.r (h : P.Through a) : ContinuousAt P.r a := h.x.norm

lemma Through.p (h : P.Through a) : ContinuousAt P.p a := by
  by_cases hx : P.X a = 0
  · have hz : P.r a = 0 := by simp [Path.r,hx]
    rw [continuousAt_iff_punctured_nhds,show P.p a = 0 by simp [Path.p,hz]]
    have hh : ContinuousAt (fun t => P.r t * (2*(P.k + P.r t*P.h t))) a :=
      h.r.mul (continuousAt_const.mul (continuousAt_const.add (h.r.mul h.energy)))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have q := hh.sqrt.continuousWithinAt (s := {a}ᶜ) |>.tendsto
    simp only [hz,zero_mul,Real.sqrt_zero] at q
    apply q.congr'
    filter_upwards [h.near] with t ht
    rw [← ht.r_energy,Path.p,norm_smul,Real.norm_eq_abs,abs_of_pos ht.pos]
    rw [show P.r t * (P.r t * ‖P.v t‖^2) = (P.r t * ‖P.v t‖)^2 by ring,
      Real.sqrt_sq (mul_nonneg ht.pos.le (norm_nonneg _))]
  have hv : ContinuousAt P.v a := (h.regular hx).inner.continuousAt
  exact h.r.smul hv

lemma Through.axis (h : P.Through a) : ContinuousAt P.axis a := by
  by_cases hx : P.X a = 0
  · rw [continuousAt_iff_punctured_nhds,show P.axis a = P.D from ite_eq_left hx]
    exact (h.face hx).congr' (h.near.mono fun _ o => o.axis.symm)
  exact ((h.r.inv₀ (norm_ne_zero_iff.mpr hx)).smul h.x).congr
    ((h.x.eventually_ne hx).mono fun _ hn => (show P.axis _ = _ from ite_eq_right hn).symm)

lemma Through.H (h : P.Through a) : ContinuousAt P.H a := by
  have e : P.H = fun s => ⟪P.axis s,P.p s⟫ := by
    ext s
    by_cases hs : P.X s = 0
    · simp [Path.H,Path.p,Path.r,hs]
    rw [Path.axis,ite_eq_right hs,unitEdge,Path.p,real_inner_smul_left,real_inner_smul_right]
    exact (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hs) _).symm
  rw [e]
  exact h.axis.inner h.p

/-- Multiplying H' by the separation removes the singularity. -/
def B (P : Path) (t : ℝ) := P.k + P.r t * (2*P.h t + ⟪P.X t,P.F t⟫)

lemma Ordinary.radial_force (o : P.Ordinary t) : HasDerivAt P.H (P.B t / P.r t) t := by
  have hp := o.pos
  convert! o.H_rate using 1
  unfold B
  field_simp
  ring

lemma Through.B (h : P.Through a) : ContinuousAt P.B a :=
  continuousAt_const.add (h.r.mul ((continuousAt_const.mul h.energy).add (h.x.inner h.F)))

lemma Through.B_limit (h : P.Through a) (hx : P.X a = 0) :
    Tendsto P.B (𝓝[≠] a) (𝓝 P.k) := by
  simpa only [show P.B a = P.k by simp [Path.B,Path.r,hx]] using
    (h.B.continuousWithinAt (s := {a}ᶜ)).tendsto

lemma Through.stretch (h : P.Through a) (hx : P.X a = 0) :
    ∀ᶠ t in 𝓝[≠] a, P.H t ≠ 0 := by
  have hd : ∀ᶠ t in 𝓝[≠] a, HasDerivAt P.H (P.B t / P.r t) t :=
    h.near.mono fun _ o => o.radial_force
  have hr : Tendsto P.r (𝓝[≠] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,h.near.mono fun _ o => o.pos⟩
    simpa only [show P.r a = 0 by simp [Path.r,hx]] using
      (h.r.continuousWithinAt (s := {a}ᶜ)).tendsto
  have u : Tendsto (fun t => P.H t / (t-a)) (𝓝[≠] a) atTop := by
    refine HasDerivAt.lhopital_zero_nhdsNE hd
      (Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const a)
      (Eventually.of_forall fun _ => one_ne_zero) ?_ ?_ ?_
    · simpa only [show P.H a = 0 by simp [Path.H,hx]] using
        (h.H.continuousWithinAt (s := {a}ᶜ)).tendsto
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a
    simpa only [div_one,div_eq_mul_inv,inv_one,mul_one,Function.comp_def] using
      (h.B_limit hx).pos_mul_atTop P.k_pos (tendsto_inv_nhdsGT_zero.comp hr)
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with t ht
  exact left_ne_zero_of_mul (show P.H t * (t-a)⁻¹ ≠ 0 by rw [←div_eq_mul_inv]; exact ht.ne')

/-- On either side of the collision, (H²)' / r' = 2 B. -/
lemma Through.ratio (h : P.Through a) (hx : P.X a = 0) :
    Tendsto (fun t => P.H t^2 / P.r t) (𝓝[≠] a) (𝓝 (2*P.k)) := by
  have hd : ∀ᶠ t in 𝓝[≠] a,
      HasDerivAt (fun t => P.H t^2) (2 * P.H t * (P.B t / P.r t)) t := by
    filter_upwards [h.near] with t o
    simpa using o.radial_force.fun_pow 2
  have g : ∀ᶠ t in 𝓝[≠] a, HasDerivAt P.r ((P.r t)⁻¹*P.H t) t :=
    h.near.mono fun _ o => o.radial
  have hn := h.near.and (h.stretch hx)
  refine HasDerivAt.lhopital_zero_nhdsNE hd g
    (hn.mono fun t o => mul_ne_zero (inv_ne_zero o.1.pos.ne') o.2) ?_ ?_ ?_
  · simpa [Path.H,hx] using (h.H.continuousWithinAt (s := {a}ᶜ)).tendsto.pow 2
  · simpa [Path.r,hx] using (h.r.continuousWithinAt (s := {a}ᶜ)).tendsto
  refine ((h.B_limit hx).const_mul 2).congr' ?_
  filter_upwards [hn] with t o
  have hr := o.1.pos
  have hp := o.2
  field_simp

lemma Through.cubed (h : P.Through a) (hx : P.X a = 0) :
    Tendsto (fun t => P.H t^3 / (t-a)) (𝓝[≠] a) (𝓝 (3*(2*P.k)*P.k)) := by
  have hf : ∀ᶠ t in 𝓝[≠] a,
      HasDerivAt (fun t => P.H t^3) (3 * (P.H t^2 / P.r t) * P.B t) t := by
    filter_upwards [h.near] with t o
    convert! o.radial_force.pow 3 using 1
    norm_num
    ring
  have hd : ∀ᶠ t in 𝓝[≠] a, HasDerivAt (fun s => s-a) (1:ℝ) t :=
    Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const a
  have l : Tendsto (fun t => P.H t^3 / (t-a)) (𝓝[≠] a) (𝓝 (3*(2*P.k)*P.k)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE hf hd (Eventually.of_forall fun _ => one_ne_zero) ?_ ?_ ?_
    · simpa [Path.H,hx] using (h.H.continuousWithinAt (s := {a}ᶜ)).tendsto.pow 3
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a
    simpa only [div_one,show P.B a = P.k by simp [Path.B,Path.r,hx]] using
      ((h.ratio hx).const_mul 3).mul (h.B.continuousWithinAt (s := {a}ᶜ)).tendsto
  exact l

/-- Cubing H and squaring the result gives the two-thirds law
without choosing an auxiliary time, a root of the gap, or a plane. -/
theorem Through.impact (h : P.Through a) (hx : P.X a = 0) :
    Tendsto (fun t => P.r t^3 / (t-a)^2) (𝓝[≠] a) (𝓝 (9*(P.k/2))) := by
  have k := P.k_pos
  have l := h.cubed hx
  have w := (l.pow 2).div ((h.ratio hx).pow 3) (by positivity)
  rw [show (3*(2*P.k)*P.k)^2 / (2*P.k)^3 = 9*(P.k/2) by field_simp; ring] at w
  refine w.congr' ?_
  filter_upwards [h.near,h.stretch hx,eventually_mem_nhdsWithin] with t o n hn
  have ht := sub_ne_zero.mpr (show t ≠ a from hn)
  have hr := o.pos
  simp only [Pi.div_apply]
  field_simp

/-- The same ratio determines the limiting vector, without choosing axes. -/
lemma Ordinary.square (o : P.Ordinary t) :
    ‖P.T t - P.k • P.axis t‖^2 =
    2*P.h t*P.H t^2 - 2*P.k*(P.H t^2/P.r t) + 4*P.k^2 := by
  have hp := o.pos
  rw [o.T,o.axis,show P.H t • P.v t - P.k • (P.r t)⁻¹ • P.X t -
      P.k • (P.r t)⁻¹ • P.X t = P.H t • P.v t -
      (2*P.k) • (P.r t)⁻¹ • P.X t by module,← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (P.X t) (P.v t),real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,o.energy]
  unfold H
  have he : ‖P.X t‖ = P.r t := rfl
  rw [he]
  field_simp
  ring

lemma Through.T (h : P.Through a) : ContinuousAt P.T a := by
  by_cases hx : P.X a = 0
  · have q := ((h.energy.const_mul 2).mul (h.H.pow 2)).continuousWithinAt (s := {a}ᶜ)
    have l := (q.tendsto.sub ((h.ratio hx).const_mul (2*P.k))).add_const (4*P.k^2)
    simp only [Pi.mul_apply,Pi.pow_apply] at l
    rw [show 2*P.h a*P.H a^2 - 2*P.k*(2*P.k) + 4*P.k^2 = 0 by
      simp [Path.H,hx]; ring] at l
    have w : Tendsto (fun t => P.T t - P.k • P.axis t) (𝓝[≠] a) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have u : Tendsto (fun t => ‖P.T t - P.k • P.axis t‖^2) (𝓝[≠] a) (𝓝 0) :=
        l.congr' (h.near.mono fun _ o => o.square.symm)
      simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using u.sqrt
    rw [continuousAt_iff_punctured_nhds]
    have y := (h.axis.const_smul P.k).continuousWithinAt (s := {a}ᶜ)
    rw [show P.T a = P.k • P.axis a by simp [Path.T,Path.axis,hx]]
    have l' := w.add y.tendsto
    rw [zero_add] at l'
    exact l'.congr' (Eventually.of_forall fun t => sub_add_cancel _ _)
  exact (h.regular hx).T_rate.continuousAt

lemma project {X : Vector} {v} (h : HasDerivAt X v t) (i : Fin 3) :
    HasDerivAt (fun s => X s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h

lemma at_coord {X : Vector} (h : ContinuousAt X t) (i : Fin 3) :
    ContinuousAt (fun s => X s i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp h

end ThreeBody.Space.Binary.Path

/-! ## The observable clock -/

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

lemma Ordinary.through (o : P.Ordinary t) (h : ∀ᶠ s in 𝓝 t, P.Ordinary s) :
    P.Through t :=
  ⟨o.x.continuousAt,o.y.differentiableAt,o.second,o.third,fun _ => o,
   h.filter_mono nhdsWithin_le_nhds,fun e => (o.first e).elim⟩

lemma Through.local_laws (h : P.Through a) : ∀ᶠ t in 𝓝 a, P.Through t := by
  let U := {s | s ≠ a → P.Ordinary s}
  have e : U ∈ 𝓝 a := eventually_nhdsWithin_iff.mp h.near
  filter_upwards [eventually_eventually_nhds.mpr e] with t ht
  rcases eq_or_ne t a with rfl|hn
  · exact h
  have b : ∀ᶠ s in 𝓝 t, P.Ordinary s := by
    filter_upwards [show ∀ᶠ s in 𝓝 t, s ∈ U from ht, isOpen_ne.mem_nhds hn] with s hs ne
    exact hs ne
  exact b.self_of_nhds.through b

lemma Ordinary.dI (o : P.Ordinary t) : HasDerivAt P.I (2*P.J t) t := by
  convert! (o.x.norm_sq.const_mul P.μ).add (o.y.norm_sq.const_mul P.ν) using 1
  unfold J H
  ring

lemma Through.J (h : P.Through a) : ContinuousAt P.J a :=
  (continuousAt_const.mul h.H).add (continuousAt_const.mul (h.y.continuousAt.inner h.w))

lemma Through.dI (h : P.Through a) : HasDerivAt P.I (2*P.J a) a := by
  have hc : ContinuousAt P.I a :=
    (continuousAt_const.mul (h.x.norm.pow 2)).add
      (continuousAt_const.mul (h.y.continuousAt.norm.pow 2))
  exact Clock.removable hc (continuousAt_const.mul h.J) (h.near.mono fun _ o => o.dI)

lemma inv_length {x : E} (h : x ≠ 0) : ‖x‖⁻¹^3*⟪x,x⟫ = ‖x‖⁻¹ := by
  rw [real_inner_self_eq_norm_sq]
  have := norm_ne_zero_iff.mpr h
  field_simp

/-- The two outside attractions contribute exactly minus their potential. -/
lemma Ordinary.virial (o : P.Ordinary t) :
    P.μ * ⟪P.X t,P.F t⟫ + P.ν * ⟪P.Y t,P.Q t⟫ = -P.U t := by
  have er : ⟪P.R t,P.R t⟫ = ⟪P.Y t,P.R t⟫ + P.c * ⟪P.X t,P.R t⟫ := by
    rw [←real_inner_smul_left,←inner_add_left]
    rfl
  have es : ⟪P.S t,P.S t⟫ = ⟪P.Y t,P.S t⟫ - P.b * ⟪P.X t,P.S t⟫ := by
    rw [←real_inner_smul_left,←inner_sub_left]
    rfl
  calc
    _ = -P.M.G*P.M.m₁*(P.M.m₂*(P.u t^3*⟪P.R t,P.R t⟫)+
          P.M.m₃*(P.z t^3*⟪P.S t,P.S t⟫)) := by
      rw [er,es]
      simp only [F,Q,real_inner_smul_right,inner_add_right,inner_sub_right]
      have := P.M.total_pos
      have := P.pair_pos
      unfold μ ν b c
      field_simp
      ring
    _ = _ := by
      unfold U u z
      rw [inv_length o.second,inv_length o.third]
      ring

lemma Ordinary.dJ (o : P.Ordinary t) :
    HasDerivAt P.J (2*P.e + P.μ*P.k*(P.r t)⁻¹ + P.U t) t := by
  have hd := (o.H_rate.const_mul P.μ).add ((o.y.inner ℝ o.outer).const_mul P.ν)
  rw [real_inner_self_eq_norm_sq] at hd
  have he : P.h t * P.μ = P.e + P.U t - P.ν*‖P.w t‖^2/2 :=
    div_mul_cancel₀ _ P.μ_pos.ne'
  convert! hd using 1
  linear_combination -2*he - o.virial

variable {C : ℝ}

lemma denom (P : Path) (hc : 0 < C+2*P.e) (s : ℝ) :
    0 < P.μ*P.k + P.r s*(C+2*P.e+P.U s) := by
  have hu : 0 ≤ P.U s := by
    have := P.M.grav
    have h₁ := P.M.h₁
    have h₂ := P.M.h₂
    have h₃ := P.M.h₃
    unfold U u z
    positivity
  exact add_pos_of_pos_of_nonneg (mul_pos P.μ_pos P.k_pos)
    (mul_nonneg (norm_nonneg _) (add_nonneg hc.le hu))

lemma Through.scale (h : P.Through a) (hc : 0 < C+2*P.e) :
    ContinuousAt (P.scale C) a :=
  (continuousAt_const.add (h.r.mul (continuousAt_const.add h.U))).inv₀ (P.denom hc a).ne'

lemma Through.read (h : P.Through a) (C : ℝ) :
    pace P.I C =ᶠ[𝓝 a] fun t => P.J t + C*t := by
  filter_upwards [h.local_laws] with s hs
  rw [pace,hs.dI.deriv]
  ring

lemma Through.pace_cont (h : P.Through a) (C : ℝ) :
    ContinuousAt (pace P.I C) a :=
  (h.J.add (continuousAt_const.mul continuousAt_id)).congr (h.read C).symm

lemma Through.fast (h : P.Through a) (hc : 0 < C+2*P.e) :
    ∀ᶠ t in 𝓝[≠] a, 0 < P.speed C t ∧ HasDerivAt (pace P.I C) (P.speed C t)⁻¹ t := by
  filter_upwards [h.near,h.local_laws.filter_mono nhdsWithin_le_nhds] with t o f
  refine ⟨mul_pos o.pos (inv_pos.mpr (P.denom hc t)),?_⟩
  have hd := (o.dJ.add ((hasDerivAt_id' t).const_mul C)).congr_of_eventuallyEq (f.read C)
  convert! hd using 1
  have hr := o.pos
  rw [speed,Path.scale,mul_inv_rev,inv_inv]
  field_simp
  ring

end ThreeBody.Space.Binary.Path

end
end

/-! ## The same finite algebra for every mass, energy and drift

Each row below is a real-valued map of a path P, a drift C, and a time t.
Only the displayed entries of P are used. Eleven scalar parameters supplement
the 21 moving coordinates. Their derivatives vanish. In particular, every
right hand side is a polynomial independent of which paths are compared.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary.Path
open Clock

structure State where
  P : Path
  C : ℝ
  t : ℝ

abbrev Scalar := State → ℝ
abbrev Field3 := State → E
abbrev coeff (f : Path → ℝ → ℝ) : Scalar := fun j => f j.P j.C
abbrev atTime {V : Type} (f : Path → ℝ → V) : State → V := fun j => f j.P j.t
abbrev factorAt : Scalar := fun j => j.P.scale j.C j.t
abbrev speedAt : Scalar := fun j => j.P.speed j.C j.t
abbrev view {V : Type} (P : Path) (C : ℝ) (f : State → V) := fun t => f ⟨P,C,t⟩

def parameters : Set (Path → ℝ → ℝ) :=
  {fun P _ => P.e, fun P _ => P.k, fun P _ => P.μ⁻¹, fun P _ => P.ν,
   fun P _ => P.b, fun P _ => P.c, fun P _ => P.M.G*P.M.m₁, fun P _ => -P.M.G*P.M.total,
   fun P _ => P.M.m₂, fun P _ => P.M.m₃, fun P C => C+2*P.e}

def block (X : Field3) := Set.range fun i : Fin 3 => fun j => X j i

def moving : Set Scalar :=
  insert State.t (insert (atTime Path.r) (insert (atTime Path.H)
    (insert (atTime Path.u) (insert (atTime Path.z) (insert factorAt
    (block (atTime Path.X) ∪ (block (atTime Path.Y) ∪ (block (atTime Path.p) ∪
      (block (atTime Path.w) ∪ block (atTime Path.T))))))))))

def entries : Set Scalar := coeff '' parameters ∪ moving

lemma finite : entries.Finite := by
  apply Set.Finite.union
  · exact Set.Finite.image _ (by simp [parameters])
  unfold moving block
  repeat' apply Set.Finite.insert
  exact (Set.finite_range _).union ((Set.finite_range _).union ((Set.finite_range _).union
    ((Set.finite_range _).union (Set.finite_range _))))

lemma rows {T : Scalar → Prop} :
    (∀ x ∈ moving, T x) ↔
    T State.t ∧ T (atTime Path.r) ∧ T (atTime Path.H) ∧ T (atTime Path.u) ∧
    T (atTime Path.z) ∧ T factorAt ∧
    (∀ i, T (fun j => j.P.X j.t i)) ∧ (∀ i, T (fun j => j.P.Y j.t i)) ∧
    (∀ i, T (fun j => j.P.p j.t i)) ∧ (∀ i, T (fun j => j.P.w j.t i)) ∧
    (∀ i, T (fun j => j.P.T j.t i)) := by
  simp only [moving,block,atTime,Set.forall_mem_insert,Set.forall_mem_union,Set.forall_mem_range]

variable {P : Path} {C a : ℝ}

lemma Through.continuous_entries (h : P.Through a) (hc : 0 < C+2*P.e) :
    ∀ x ∈ entries, ContinuousAt (view P C x) a := by
  rw [entries,Set.forall_mem_union,Set.forall_mem_image]
  exact ⟨fun _ _ => continuousAt_const,rows.mpr
    ⟨continuousAt_id,h.r,h.H,h.data.2.2.1,h.data.2.2.2,h.scale hc,
      at_coord h.x,at_coord h.y.continuousAt,at_coord h.p,at_coord h.w,at_coord h.T⟩⟩

/-- Scalar and vector polynomials in the entries. -/
def Term (A : Subalgebra ℝ Scalar) (f : Scalar) := f ∈ A
def Triple (A : Subalgebra ℝ Scalar) (X : Field3) :=
  ∀ i, Term A (fun s => X s i)

variable {A : Subalgebra ℝ Scalar} {u v : Scalar} {X Y : Field3}

lemma number {c : ℝ} : Term A (fun _ => c) := A.algebraMap_mem c
lemma Term.add (h : Term A u) (g : Term A v) : Term A (fun s => u s + v s) :=
  A.add_mem h g
lemma Term.sub (h : Term A u) (g : Term A v) : Term A (fun s => u s - v s) :=
  A.sub_mem h g
lemma Term.mul (h : Term A u) (g : Term A v) : Term A (fun s => u s * v s) :=
  A.mul_mem h g
lemma Term.power (h : Term A u) (n : ℕ) : Term A (fun s => u s ^ n) :=
  A.pow_mem h n

lemma Triple.add (h : Triple A X) (g : Triple A Y) :
    Triple A (fun s => X s + Y s) :=
  fun i => (h i).add (g i)
lemma Triple.sub (h : Triple A X) (g : Triple A Y) :
    Triple A (fun s => X s - Y s) :=
  fun i => (h i).sub (g i)
lemma Term.smul (h : Term A u) (g : Triple A X) :
    Triple A (fun s => u s • X s) :=
  fun i => h.mul (g i)
lemma Triple.dot (h : Triple A X) (g : Triple A Y) :
    Term A (fun s => ⟪X s,Y s⟫) := by
  simp only [dot3]
  exact (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

/-- Only the Newtonian equations at an ordinary point enter this condition. -/
def Rule (A : Subalgebra ℝ Scalar) (x : Scalar) : Prop :=
  ∃ y ∈ A, ∀ {P : Path} {C t : ℝ}, 0 < C+2*P.e → P.Ordinary t →
    ∃ v : ℝ, HasDerivAt (view P C x) v t ∧ P.speed C t * v = y ⟨P,C,t⟩

lemma scalar_rule {f : Path → ℝ → ℝ} : Rule A (coeff f) :=
  ⟨0,A.zero_mem,fun {P C t} _ _ => ⟨0,hasDerivAt_const t (f P C),mul_zero _⟩⟩

lemma vector_rule (g : Triple A Y)
    (e : ∀ {P : Path} {C t : ℝ}, 0 < C+2*P.e → P.Ordinary t →
      ∃ v, HasDerivAt (view P C X) v t ∧ P.speed C t • v = Y ⟨P,C,t⟩) (i : Fin 3) :
    Rule A (fun s => X s i) := by
  refine ⟨_,g i,?_⟩
  intro P C t hc o
  obtain ⟨v,hv,q⟩ := e hc o
  exact ⟨_,project hv i,congrArg (fun x : E => x i) q⟩

lemma inverse_rule (f : Triple A X) (g : Triple A Y)
    (p : Term A (fun s => ‖X s‖⁻¹))
    (e : ∀ {P : Path} {C t : ℝ}, 0 < C+2*P.e → P.Ordinary t →
       X ⟨P,C,t⟩ ≠ 0 ∧ ∃ v, HasDerivAt (view P C X) v t ∧ P.speed C t • v = Y ⟨P,C,t⟩) :
    Rule A (fun s => ‖X s‖⁻¹) := by
  refine ⟨_,(number (c := -1)).mul ((p.power 3).mul (f.dot g)),?_⟩
  intro P C t hc o
  obtain ⟨hn,v,hv,q⟩ := e hc o
  refine ⟨_,reciprocal_rate hv hn,?_⟩
  rw [←q,real_inner_smul_right]
  ring

/-- Differentiate the reciprocal defining the scale once. The same formula
works for every member of the family. -/
lemma scale_rule
    (r : Term A (atTime Path.r)) (u : Term A (atTime Path.u))
    (z : Term A (atTime Path.z)) (l : Term A factorAt)
    (g : Term A (fun j => j.P.M.G*j.P.M.m₁))
    (m : Term A (fun j => j.P.M.m₂)) (n : Term A (fun j => j.P.M.m₃))
    (b : Term A (fun j => j.C+2*j.P.e))
    (hr : Rule A (atTime Path.r)) (hu : Rule A (atTime Path.u))
    (hz : Rule A (atTime Path.z)) : Rule A factorAt := by
  obtain ⟨R,hR,eR⟩ := hr
  obtain ⟨U,hU,eU⟩ := hu
  obtain ⟨Z,hZ,eZ⟩ := hz
  have aR : Term A R := hR
  have aU : Term A U := hU
  have aZ : Term A Z := hZ
  have pg := g.mul ((m.mul aU).add (n.mul aZ))
  have pd := b.add (g.mul ((m.mul u).add (n.mul z)))
  refine ⟨_,(number (c := -1)).mul ((l.power 2).mul ((aR.mul pd).add (r.mul pg))),?_⟩
  intro P C t hc o
  obtain ⟨v,dv,er⟩ := eR hc o
  obtain ⟨w,dw,eu⟩ := eU hc o
  obtain ⟨y,dy,ez⟩ := eZ hc o
  have dU := ((dw.const_mul P.M.m₂).add (dy.const_mul P.M.m₃)).const_mul (P.M.G*P.M.m₁)
  have dd := (dv.mul (dU.const_add (C+2*P.e))).const_add (P.μ*P.k)
  refine ⟨_,dd.inv (P.denom hc t).ne',?_⟩
  rw [←er,←eu,←ez]
  simp only [factorAt,view,atTime,scale,Path.U,Pi.add_apply,Pi.mul_apply,div_eq_mul_inv,inv_pow]
  ring

end ThreeBody.Space.Binary.Path
end
end

/-! ## The polynomial differential equations

After multiplication by dt/ds, the only apparent singularities in the rates
of p and T cancel. At the missing point we use continuity, once for every row.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {C t a : ℝ} {A : Subalgebra ℝ Scalar}

lemma scaled_v (P : Path) (C t : ℝ) : P.speed C t • P.v t = P.scale C t • P.p t := by
  rw [speed,Path.p,mul_comm,smul_smul]

lemma fields (gen : ∀ x ∈ entries, Term A x) : ∀ x ∈ entries, Rule A x := by
  rw [entries,Set.forall_mem_union,Set.forall_mem_image] at gen ⊢
  refine ⟨fun _ _ => scalar_rule,?_⟩
  obtain ⟨fixed,move⟩ := gen
  simp only [parameters,Set.forall_mem_insert,Set.forall_mem_singleton] at fixed
  obtain ⟨e,k,m,ν,b,c,g,G,m₂,m₃,B⟩ := fixed
  obtain ⟨_,r,H,u,z,l,X,Y,p,w,T⟩ := rows.mp move
  have x : Triple A (atTime Path.X) := X
  have y : Triple A (atTime Path.Y) := Y
  have tp : Triple A (atTime Path.p) := p
  have tw : Triple A (atTime Path.w) := w
  have tT : Triple A (atTime Path.T) := T
  have d : Term A speedAt := r.mul l
  have R : Triple A (atTime Path.R) := y.add (c.smul x)
  have S : Triple A (atTime Path.S) := y.sub (b.smul x)
  have F : Triple A (atTime Path.F) := g.smul (((z.power 3).smul S).sub ((u.power 3).smul R))
  have Q : Triple A (atTime Path.Q) := G.smul
    (((b.mul (u.power 3)).smul R).add ((c.mul (z.power 3)).smul S))
  have U : Term A (atTime Path.U) := g.mul ((m₂.mul u).add (m₃.mul z))
  have E : Term A (atTime Path.h) := by
    change Term A (fun j => j.P.h j.t)
    simp only [Path.h,←real_inner_self_eq_norm_sq,div_eq_mul_inv]
    exact ((e.add U).sub ((ν.mul (tw.dot tw)).mul number)).mul m
  have ur : Rule A (atTime Path.u) := by
    refine inverse_rule R ((d.smul tw).add (c.smul (l.smul tp))) u ?_
    intro P C t _ o
    refine ⟨o.second,_,o.y.add (o.x.const_smul P.c),?_⟩
    rw [smul_add,smul_comm (P.speed C t) P.c,scaled_v]
  have zr : Rule A (atTime Path.z) := by
    refine inverse_rule S ((d.smul tw).sub (b.smul (l.smul tp))) z ?_
    intro P C t _ o
    refine ⟨o.third,_,o.y.sub (o.x.const_smul P.b),?_⟩
    rw [smul_sub,smul_comm (P.speed C t) P.b,scaled_v]
  have rr : Rule A (atTime Path.r) := by
    refine ⟨_,l.mul H,?_⟩
    intro P C t _ o
    refine ⟨_,o.radial,?_⟩
    have hr := o.pos
    simp only [speed,factorAt,atTime]
    field_simp
  refine rows.mpr ⟨⟨_,d,?_⟩,rr,?_,ur,zr,scale_rule r u z l g m₂ m₃ B rr ur zr,
    ?_,?_,?_,?_,?_⟩
  · exact fun {P C t} _ _ => ⟨1,hasDerivAt_id' t,mul_one _⟩
  · refine ⟨_,l.mul (k.add (r.mul (((number (c := 2)).mul E).add (x.dot F)))),?_⟩
    intro P C t _ o
    refine ⟨_,o.H_rate,?_⟩
    have hr := o.pos
    simp only [speed,factorAt,coeff,atTime]
    field_simp
    ring
  · exact vector_rule (l.smul tp) (fun {P C t} _ o => ⟨_,o.x,scaled_v P C t⟩)
  · exact vector_rule (d.smul tw) (fun _ o => ⟨_,o.y,rfl⟩)
  · refine vector_rule (l.smul (tT.add ((r.power 2).smul F))) ?_
    intro P C t _ o
    refine ⟨_,o.p_rate,?_⟩
    rw [smul_smul,speed,mul_comm,inv_mul_cancel_left₀ o.pos.ne']
  · exact vector_rule (d.smul Q) (fun _ o => ⟨_,o.outer,rfl⟩)
  refine vector_rule (l.smul
    (((((number (c := 2)).mul E).add (x.dot F)).smul tp).add ((r.mul H).smul F))) ?_
  intro P C t _ o
  refine ⟨_,o.T_rate,?_⟩
  simp only [speed,factorAt,atTime,Path.p]
  module

def runs (s : ℝ) (x : ℝ → State) : Prop :=
  ∃ (P : Path) (C a : ℝ) (p : Trace), P.Through a ∧ 0 < C+2*P.e ∧
    Inverse (pace P.I C) (P.speed C) p a ∧ s = pace P.I C a ∧
    x = fun u => ⟨P,C,p u⟩

def clocks := Family.Output runs State.t

lemma generated : ∀ x ∈ entries, Term (Algebra.adjoin ℝ entries) x :=
  fun _ h => Algebra.subset_adjoin h

lemma time_mem : State.t ∈ Algebra.adjoin ℝ entries :=
  (rows.mp fun x hx => generated x (Or.inr hx)).1

lemma rules : Family.Rules entries runs := by
  intro x hx
  obtain ⟨y,hy,r⟩ := fields generated x hx
  refine ⟨y,hy,?_⟩
  rintro _ _ ⟨P,C,a,p,h,hc,hp,rfl,rfl⟩
  have c := h.continuous_entries hc
  have cy : ContinuousAt (view P C y) a := by
    clear r
    induction hy using Algebra.adjoin_induction with
    | mem _ h => exact c _ h
    | algebraMap _ => exact continuousAt_const
    | add _ _ _ _ x y => exact x.add y
    | mul _ _ _ _ x y => exact x.mul y
  have rate : Scaled a (P.speed C) (view P C x) (view P C y) :=
    h.near.mono fun _ o => r hc o
  exact rate.recover hp (c x hx) cy

theorem bound : ∃ n, Decides clocks n := rules.uniform finite time_mem

end ThreeBody.Space.Binary.Path
end
end

/-! ## The inverse clock has order one or three

At a binary the rescaled radial quantity H has positive speed and
H³/(t−a) tends to 6k². Their quotient gives the cubic coefficient of
physical time. At an ordinary instant dt/ds itself is strictly positive.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {C a : ℝ} {p : Trace}

lemma Through.inverse_rate (h : P.Through a) (hc : 0 < C+2*P.e)
    (hi : Inverse (pace P.I C) (P.speed C) p a) :
    HasDerivAt p (P.speed C a) (pace P.I C a) := by
  have hd : ContinuousAt (P.speed C) (p (pace P.I C a)) := by
    rw [hi.left.self_of_nhds]
    exact h.r.mul (h.scale hc)
  simpa only [Function.comp_apply,hi.left.self_of_nhds] using
    Clock.removable hi.cont (hd.comp hi.cont) hi.rate

lemma Through.leading (h : P.Through a) (hc : 0 < C+2*P.e)
    (hi : Inverse (pace P.I C) (P.speed C) p a) (hx : P.X a = 0) :
    ∃ L > 0, Tendsto (fun s => (p s-a)/(s-pace P.I C a)^3)
      (𝓝[≠] (pace P.I C a)) (𝓝 L) := by
  have k := P.k_pos
  have pos : 0 < P.scale C a := inv_pos.mpr (P.denom hc a)
  have sc : Scaled a (P.speed C) P.H (fun t => P.scale C t * P.B t) := by
    filter_upwards [h.near] with t o
    refine ⟨_,o.radial_force,?_⟩
    have := o.pos
    rw [speed]
    field_simp
  have v := (sc.recover hi h.H ((h.scale hc).mul h.B)).self_of_nhds.tendsto_slope
  simp only [Function.comp_apply,hi.left.self_of_nhds,
    show P.B a = P.k by simp [Path.B,Path.r,hx]] at v
  refine ⟨(P.scale C a * P.k)^3 / (3*(2*P.k)*P.k),by positivity,?_⟩
  refine ((v.pow 3).div ((h.cubed hx).comp hi.thin) (by positivity)).congr' ?_
  filter_upwards [hi.thin.eventually (h.stretch hx),hi.thin.eventually eventually_mem_nhdsWithin,
    self_mem_nhdsWithin] with s hn ht hs
  have nt := sub_ne_zero.mpr (show p s ≠ a from ht)
  have ns := sub_ne_zero.mpr (show s ≠ pace P.I C a from hs)
  simp only [Pi.div_apply,slope_def_field,Function.comp_apply,hi.left.self_of_nhds,
    show P.H a = 0 by simp [Path.H,hx],sub_zero]
  field_simp

lemma Through.chart (h : P.Through a) (hc : 0 < C+2*P.e) : Chart clocks P.I C a := by
  have cw := h.local_laws.mono fun _ q => q.pace_cont C
  obtain ⟨p,hi⟩ := Clock.inverse cw (h.fast hc)
  have r : runs (pace P.I C a) (fun s => ⟨P,C,p s⟩) :=
    ⟨P,C,a,p,h,hc,hi,rfl,rfl⟩
  have sp : Smooth (pace P.I C a) p := rules.smooth time_mem r
  refine ⟨h.local_laws.mono fun _ f => f.dI.differentiableAt,cw,?_,
    p,P.speed C,hi,⟨_,r,rfl⟩,sp⟩
  apply regular_root cw sp hi.left
  by_cases hx : P.X a = 0
  · exact .inr (h.leading hc hi hx)
  left
  rw [(h.inverse_rate hc hi).deriv]
  exact (mul_pos (h.regular hx).pos (inv_pos.mpr (P.denom hc a))).ne'

end ThreeBody.Space.Binary.Path
end
end

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

/-! ## Reading a contact from the scalar observation -/

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

/-- Recover the type of the observation directly from twice differentiability.
The derivative of the inverse clock is zero exactly at contact. -/
theorem Through.ordinary_iff (h : P.Through a) {C : ℝ} (hc : 0 < C+2*P.e) :
    P.X a ≠ 0 ↔ DifferentiableAt ℝ (deriv P.I) a := by
  constructor
  · intro hx
    apply (((h.regular hx).dJ.const_mul 2).congr_of_eventuallyEq
      (f₁ := deriv P.I) ?_).differentiableAt
    exact h.local_laws.mono fun t u => u.dI.deriv
  intro h₂ hx
  obtain ⟨p,hi⟩ := Clock.inverse (h.local_laws.mono fun _ h => h.pace_cont _) (h.fast hc)
  let s := pace P.I C a
  have hp : HasDerivAt p 0 s := by
    simpa only [speed,Path.r,hx,norm_zero,zero_mul] using h.inverse_rate hc hi
  have hw : DifferentiableAt ℝ (pace P.I C) (p s) := by
    change DifferentiableAt ℝ _ (p (pace P.I C a))
    rw [hi.left.self_of_nhds]
    exact (h₂.div_const 2).add (differentiableAt_id.const_mul C)
  have hc' : HasDerivAt (fun s => s) (deriv (pace P.I C) (p s) * 0) s :=
    (hw.hasDerivAt.comp s hp).congr_of_eventuallyEq (hi.right.mono fun _ e => e.symm)
  have := hc'.unique (hasDerivAt_id' s)
  simp at this

end ThreeBody.Space.Binary.Path

namespace ThreeBody.Space.Tidal.Ejection

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

namespace Cycle

def masses (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩

def labels (P : Triple3) : Triple3 := (P.2.1,P.2.2,P.1)

def next (f : ℝ → Triple3) : ℝ → Triple3 := fun t => labels (f t)

lemma cont : Continuous labels := continuous_snd.fst.prodMk
  (continuous_snd.snd.prodMk continuous_fst)

lemma total (M : Masses) : (masses M).total = M.total := by
  simp only [Masses.total,masses]
  ring

lemma center (M : Masses) (P : Triple3) :
    (masses M).center (labels P) = M.center P := by
  simp only [Masses.center,total,labels]
  unfold masses
  module

lemma spread (M : Masses) (P : Triple3) :
    (masses M).spread (labels P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,labels,total]
  rw [norm_sub_rev P.1 P.2.2,norm_sub_rev P.1 P.2.1]
  unfold masses
  ring

lemma energy (M : Masses) (P Z : Triple3) :
    (masses M).energyOf (labels P) (labels Z) = M.energyOf P Z := by
  change (masses M).spread (labels Z)/2 - (masses M).binding (labels P) =
    M.spread Z/2 - M.binding P
  rw [spread]
  simp only [Masses.binding,labels]
  rw [norm_sub_rev P.1 P.2.2,norm_sub_rev P.1 P.2.1]
  unfold masses
  ring

lemma reverse_pair (x y : E) : pull (x-y) = -pull (y-x) := by
  rw [←neg_sub y x,pull,norm_neg,pull,smul_neg]

lemma accel (M : Masses) (P : Triple3) :
    (masses M).accel (labels P) = labels (M.accel P) := by
  simp only [Masses.accel,masses,labels]
  rw [reverse_pair P.1 P.2.1,reverse_pair P.1 P.2.2]
  apply Prod.ext
  · dsimp only; module
  apply Prod.ext <;> dsimp only <;> module

lemma ordinary (P : Triple3) : Sundman.ordinary (labels P) ↔ Sundman.ordinary P := by
  rw [ordinary_edges,ordinary_edges]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

lemma deriv_labels (h : HasDerivAt f Z t) :
    HasDerivAt (next f) (labels Z) t :=
  h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (next f t)) :
    (masses M).energyOf (next f t) (deriv (next f) t) = e ∧
    DifferentiableAt ℝ (next f) t ∧
    HasDerivAt (deriv (next f)) ((masses M).accel (next f t)) t := by
  have hj := (ordinary _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := deriv_labels hd.hasDerivAt
  refine ⟨by rw [hh.deriv,next,energy,he],hh.differentiableAt,?_⟩
  rw [show (masses M).accel (next f t) = labels (M.accel (f t)) from accel M _]
  apply (deriv_labels ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (deriv_labels (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight (masses M) e D (next f) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [next,spread];exact hx.apart,cont.continuousAt.comp hx.cont,?_,
    regular A ht,hx.second,hx.last,hx.first⟩
  simp only [next,center]
  exact hx.center

end Cycle
end ThreeBody.Space.Tidal.Ejection

/-! ## Determining the lifetime by continuity at a total collision -/

namespace ThreeBody.Space.Newton

variable {M : Masses} {t : ℝ} {Q V : Triple3} {F : ℝ → Triple3} {D : Set ℝ}

lemma end_limit (H : MaximalFlight M Q V D F) (ht : t ∈ _root_.closure D) (ho : t ∉ D) :
    Tendsto F (𝓝[D] t) (𝓝 (diag (M.center Q + t • M.center V))) := by
  have hi := H.flight.interval.ordConnected
  have hz := H.flight.origin
  have hn : D.Nonempty := ⟨0,hz⟩
  rcases le_total (0:ℝ) t with hp|hp
  · have hl : D ⊆ Iio t := fun a ha =>
      show a < t from lt_of_not_ge fun h => ho (hi.out hz ha ⟨hp,h⟩)
    have hb : BddAbove D := ⟨t,fun a ha => (hl ha).le⟩
    have he : sSup D = t := le_antisymm (csSup_le hn (fun a ha => (hl ha).le))
      ((closure_minimal (show D ⊆ Iic (sSup D) from fun _ => le_csSup hb) isClosed_Iic) ht)
    have h := H.ends.1 hb
    rw [he] at h
    exact h.mono_left (nhdsWithin_mono t hl)
  have hl : D ⊆ Ioi t := fun a ha =>
    show t < a from lt_of_not_ge fun h => ho (hi.out ha hz ⟨h,hp⟩)
  have hb : BddBelow D := ⟨t,fun a ha => (hl ha).le⟩
  have he : sInf D = t := le_antisymm
    ((closure_minimal (show D ⊆ Ici (sInf D) from fun _ => csInf_le hb) isClosed_Ici) ht)
    (le_csInf hn (fun a ha => (hl ha).le))
  have h := H.ends.2 hb
  rw [he] at h
  exact h.mono_left (nhdsWithin_mono t hl)

end ThreeBody.Space.Newton

namespace ThreeBody.Space.Tidal.LongRange

def inertiaAt (M : Masses) (f : ℝ → Triple3) (t : ℝ) := M.spread (f t)

end ThreeBody.Space.Tidal.LongRange

namespace ThreeBody.Space.Signal

open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

lemma spread_cont (M : Masses) : Continuous (M.spread (E := E)) := by
  unfold Masses.spread Masses.relative
  fun_prop

lemma inside_limit (H : MaximalFlight M X V D f) (ht : t ∈ D) :
    ContinuousAt (inertiaAt M f) t :=
  (spread_cont M).continuousAt.comp (H.flight.laws t ht).cont

lemma boundary_limit (H : MaximalFlight M X V D f)
    (ht : t ∈ _root_.closure D) (ho : t ∉ D) :
    Tendsto (inertiaAt M f) (𝓝[D] t) (𝓝 0) := by
  let u := M.center X + t • M.center V
  have he : M.spread (diag u) = 0 := by simp [Masses.spread,Masses.relative,diag]
  rw [←he]
  exact (spread_cont M).continuousAt.tendsto.comp (Newton.end_limit H ht ho)

theorem inclusion (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (he : EqOn (inertiaAt M f) (inertiaAt N g) (D ∩ F)) : D ⊆ F := by
  refine H.flight.interval.subset_of_closure_inter_subset K.flight.isOpen
    ⟨0,H.flight.origin,K.flight.origin⟩ ?_
  rintro t ⟨ht,hd⟩
  by_contra h
  have : NeBot (𝓝[F] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hh : inertiaAt N g =ᶠ[𝓝[F] t] inertiaAt M f := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds hd)] with u hf hu
    exact (he ⟨hu,hf⟩).symm
  have heq := tendsto_nhds_unique
    ((boundary_limit K ht h).congr' hh) (inside_limit H hd).continuousWithinAt
  exact (H.flight.laws t hd).apart.ne heq

theorem same_interval (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (he : EqOn (inertiaAt M f) (inertiaAt N g) (D ∩ F)) : D = F :=
  Subset.antisymm (inclusion H K he)
    (inclusion K H (by rw [inter_comm];exact he.symm))

end ThreeBody.Space.Signal

/-! ## From the particle variables to the two relative coordinates -/
namespace ThreeBody.Space.Binary
open Clock Tidal.LongRange Tidal.Ejection
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {t e C : ℝ} {d : E}

def outside (M : Masses) (q : Triple3) :=
  -(leftGap q + (M.m₃ / (M.m₂+M.m₃)) • rightGap q)

def frame (M : Masses) (e : ℝ) (f : ℝ → Triple3) (d : E) : Path :=
  ⟨M,e,fun s => rightGap (f s),fun s => outside M (f s),d⟩

lemma frame_R : (frame M e f d).R t = (f t).1 - (f t).2.1 := by
  simp only [Path.R,frame,outside,leftGap,Path.c,Path.pair]
  module

lemma frame_S : (frame M e f d).S t = (f t).1 - (f t).2.2 := by
  have e : M.m₂/(M.m₂+M.m₃) = 1 - M.m₃/(M.m₂+M.m₃) := by
    have hp := add_pos M.h₂ M.h₃
    field_simp
    ring
  simp only [Path.S,frame,outside,leftGap,rightGap,Path.b,Path.pair,e]
  module

lemma size_gaps (M : Masses) (u x : E) :
    M.m₁*M.m₂/M.total * ⟪u,u⟫ + M.m₂*M.m₃/M.total * ⟪x,x⟫ +
      M.m₁*M.m₃/M.total * ⟪u+x,u+x⟫ =
    M.m₂*M.m₃/(M.m₂+M.m₃)*‖x‖^2 +
      M.m₁*(M.m₂+M.m₃)/M.total * ‖u + (M.m₃/(M.m₂+M.m₃)) • x‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  have h₁ := M.total_pos
  have h₂ := add_pos M.h₂ M.h₃
  field_simp
  unfold Masses.total
  ring

lemma size (M : Masses) (q : Triple3) :
    M.spread q = M.m₂*M.m₃/(M.m₂+M.m₃)*‖rightGap q‖^2 +
      M.m₁*(M.m₂+M.m₃)/M.total * ‖outside M q‖^2 := by
  rw [Masses.spread,Masses.relative,←gap_sum q,outside,norm_neg]
  exact size_gaps M (leftGap q) (rightGap q)

lemma frame_I : (frame M e f d).I = inertiaAt M f := funext fun s => (size M (f s)).symm

lemma weight (M : Masses) (q : Triple3) :
    (M.m₂+M.m₃) • outside M q =
      M.total • q.1 - (M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2) := by
  rw [outside,smul_neg,smul_add,smul_smul,
    mul_div_cancel₀ _ (add_pos M.h₂ M.h₃).ne']
  unfold leftGap rightGap Masses.total
  module

lemma center (M : Masses) (q : Triple3) :
    outside M q = (M.m₂+M.m₃)⁻¹ • (M.total • (q.1 - M.center q)) := by
  rw [smul_sub,Masses.center,smul_inv_smul₀ M.total_pos.ne',←weight,
    inv_smul_smul₀ (add_pos M.h₂ M.h₃).ne']

lemma base_rate {Z : Triple3} (h : HasDerivAt f Z t) :
    HasDerivAt (frame M e f d).X (rightGap Z) t ∧
      HasDerivAt (frame M e f d).Y (outside M Z) t := by
  have a := (ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  have bc := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  have b := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t bc
  have c := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t bc
  have x := c.sub b
  exact ⟨x,((b.sub a).add (x.const_smul (M.m₃ / (M.m₂+M.m₃)))).neg⟩

lemma paired (M : Masses) (q : Triple3) :
    M.m₁ • (M.accel q).1 + M.m₂ • (M.accel q).2.1 + M.m₃ • (M.accel q).2.2 = 0 := by
  simp only [Masses.accel]
  module

lemma forces :
    rightGap (M.accel (f t)) = (-(frame M e f d).k * ((frame M e f d).r t)⁻¹^3) •
        (frame M e f d).X t + (frame M e f d).F t ∧
    outside M (M.accel (f t)) = (frame M e f d).Q t := by
  constructor
  · simp only [Path.F,Path.z,Path.u,frame_R,frame_S]
    simp only [frame,Path.r,Path.k,Path.pair,rightGap,Masses.accel]
    rw [Cycle.reverse_pair (f t).2.1 (f t).1,Cycle.reverse_pair (f t).2.2 (f t).1]
    simp only [pull,inv_pow]
    module
  rw [← inv_smul_smul₀ (add_pos M.h₂ M.h₃).ne' (outside M _),weight,paired,sub_zero]
  simp only [Path.Q,Path.u,Path.z,frame_R,frame_S]
  simp only [frame,Path.b,Path.c,Path.pair,Masses.accel]
  rw [Cycle.reverse_pair (f t).2.1 (f t).1,Cycle.reverse_pair (f t).2.2 (f t).1]
  simp only [pull,inv_pow,div_eq_mul_inv]
  module

lemma potential :
    M.binding (f t) = (frame M e f d).μ*(frame M e f d).k*((frame M e f d).r t)⁻¹ +
      (frame M e f d).U t := by
  have h : (frame M e f d).μ * (frame M e f d).k = M.G*M.m₂*M.m₃ := by
    simp only [frame,Path.μ,Path.k,Path.pair]
    have hp := add_pos M.h₂ M.h₃
    field_simp
  rw [h,Masses.binding,Path.U,Path.u,Path.z,frame_R,frame_S,
    norm_sub_rev (f t).1 (f t).2.1,norm_sub_rev (f t).1 (f t).2.2]
  simp only [frame,Path.r,rightGap,div_eq_mul_inv]
  ring

end ThreeBody.Space.Binary

/-! ## Recognizing an ordinary date -/
namespace ThreeBody.Space.Binary
open Clock Tidal.LongRange Tidal.Ejection
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {t e C : ℝ} {d : E}

/-- These identities use only the ordinary acceleration and energy laws
on a neighborhood of the observation. -/
lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    (frame M e f d).Ordinary t := by
  let P := frame M e f d
  obtain ⟨he,hv,ha⟩ := (A.laws t ht).regular ho
  obtain ⟨fx,fy⟩ := base_rate (M := M) (e := e) (d := d) hv.hasDerivAt
  obtain ⟨ax,ay⟩ := base_rate (M := M) (e := e) (d := d) ha
  have vx : P.v t = rightGap (deriv f t) := fx.deriv
  have vy : P.w t = outside M (deriv f t) := fy.deriv
  have ne : ∀ᶠ s in 𝓝 t, P.v s = rightGap (deriv f s) ∧ P.w s = outside M (deriv f s) := by
    filter_upwards [A.near ht,Sundman.ordinary_near (A.laws t ht).cont ho] with s hs hn
    obtain ⟨x,y⟩ := base_rate (M := M) (e := e) (d := d) (hs.regular hn).2.1.hasDerivAt
    exact ⟨x.deriv,y.deriv⟩
  rw [ordinary_edges] at ho
  have a₁ : HasDerivAt P.v (rightGap (M.accel (f t))) t :=
    ax.congr_of_eventuallyEq (ne.mono fun _ z => z.1)
  have a₂ : HasDerivAt P.w (outside M (M.accel (f t))) t :=
    ay.congr_of_eventuallyEq (ne.mono fun _ z => z.2)
  rw [(forces (M := M) (e := e) (f := f) (d := d)).1] at a₁
  rw [(forces (M := M) (e := e) (f := f) (d := d)).2] at a₂
  refine ⟨ho.2.1,?_,?_,fx.differentiableAt.hasDerivAt,fy.differentiableAt.hasDerivAt,a₁,a₂,?_⟩
  · rw [frame_R]
    exact sub_ne_zero.mpr (sub_ne_zero.mp ho.1).symm
  · rw [frame_S]; exact ho.2.2
  change M.spread (deriv f t)/2 - M.binding (f t) = e at he
  rw [size,potential (e := e) (d := d),←vx,←vy] at he
  change (P.μ * ‖P.v t‖^2 + P.ν * ‖P.w t‖^2)/2 - (P.μ*P.k*(P.r t)⁻¹ + P.U t) = P.e at he
  change ‖P.v t‖^2 = 2*P.h t + 2*P.k*(P.r t)⁻¹
  apply mul_right_cancel₀ P.μ_pos.ne'
  rw [add_mul,mul_assoc 2 (P.h t),Path.h,div_mul_cancel₀ _ P.μ_pos.ne']
  linear_combination 2*he

def Separated (q : Triple3) : Prop := q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2

lemma Separated.ordinary {q : Triple3} (h : Separated q) :
    rightGap q ≠ 0 ↔ Sundman.ordinary q := by
  rw [ordinary_edges]
  exact ⟨fun e => ⟨sub_ne_zero.mpr h.1.symm,e,sub_ne_zero.mpr h.2⟩,fun z => z.2.1⟩

lemma through (A : Flight M e D f) (ht : t ∈ D) (h : Separated (f t)) :
    ∃ d, (frame M e f d).Through t := by
  have law := A.laws t ht
  have hx : ContinuousAt (fun s => rightGap (f s)) t :=
    law.cont.snd.snd.sub law.cont.snd.fst
  have reg : ∀ᶠ s in 𝓝 t, Separated (f s) := by
    filter_upwards [(law.cont.fst.sub law.cont.snd.fst).eventually_ne (sub_ne_zero.mpr h.1),
       (law.cont.fst.sub law.cont.snd.snd).eventually_ne (sub_ne_zero.mpr h.2)] with s h1 h2
    exact ⟨sub_ne_zero.mp h1,sub_ne_zero.mp h2⟩
  have info : ∃ d : E, DifferentiableAt ℝ (fun s => (f s).1) t ∧
      (∀ᶠ u in 𝓝[≠] t, rightGap (f u) ≠ 0) ∧
      (rightGap (f t) = 0 →
       Tendsto (fun s => unitEdge (rightGap (f s))) (𝓝[≠] t) (𝓝 d)) := by
    by_cases e : rightGap (f t) = 0
    · obtain ⟨hs,d,hd,hlim⟩ := law.second (sub_eq_zero.mp e).symm
      have hn : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
      refine ⟨d,hs,?_,fun _ => hlim⟩
      filter_upwards [hlim.eventually (isOpen_ne.mem_nhds hn)] with s nz
      intro hs
      apply nz
      change unitEdge (rightGap (f s)) = 0
      simp [unitEdge,hs]
    exact ⟨0,(law.regular (h.ordinary.mp e)).2.1.fst,
      (hx.eventually_ne e).filter_mono nhdsWithin_le_nhds,fun hn => (e hn).elim⟩
  obtain ⟨d,hs,hn,hd⟩ := info
  refine ⟨d,hx,?_,?_,?_,fun ne => regular A ht (h.ordinary.mp ne),?_,hd⟩
  · change DifferentiableAt ℝ (fun s => outside M (f s)) t
    simp only [center]
    exact ((hs.sub law.center).const_smul M.total).const_smul (M.m₂+M.m₃)⁻¹
  · rw [frame_R]
    exact sub_ne_zero.mpr h.1
  · rw [frame_S]
    exact sub_ne_zero.mpr h.2
  filter_upwards [hn,reg.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds ht)] with s n sep mem
  exact regular A mem (sep.ordinary.mp n)

def Observation (M : Masses) (f : ℝ → Triple3) (C t : ℝ) : Prop :=
  Chart Path.clocks (inertiaAt M f) C t ∧
  (Sundman.ordinary (f t) ↔ DifferentiableAt ℝ (deriv (inertiaAt M f)) t)

lemma Observation.rotate
    (h : Observation (Tidal.Ejection.Cycle.masses M) (Tidal.Ejection.Cycle.next f) C t) : Observation M f C t := by
  have e : inertiaAt (Tidal.Ejection.Cycle.masses M) (Tidal.Ejection.Cycle.next f) = inertiaAt M f :=
    funext fun s => Tidal.Ejection.Cycle.spread M (f s)
  rw [Observation,e,Tidal.Ejection.Cycle.next,Tidal.Ejection.Cycle.ordinary] at h
  exact h

lemma separated_case (A : Flight M e D f) (ht : t ∈ D) (hc : 0 < C+2*e)
    (h : Separated (f t)) : Observation M f C t := by
  obtain ⟨d,u⟩ := through A ht h
  rw [Observation,← frame_I (e := e) (d := d)]
  exact ⟨u.chart hc,h.ordinary.symm.trans (u.ordinary_iff hc)⟩

theorem observe (A : Flight M e D f) (ht : t ∈ D) (hc : 0 < C+2*e) :
    Observation M f C t := by
  by_cases eq : (f t).1 = (f t).2.1
  · have ne : (f t).1 ≠ (f t).2.2 := by
      intro en
      have no := (A.laws _ ht).apart
      simp [Masses.spread,Masses.relative,←eq,←en] at no
    exact Observation.rotate (Observation.rotate
      (separated_case (Tidal.Ejection.Cycle.flight (Tidal.Ejection.Cycle.flight A)) ht hc
        ⟨ne.symm,ne.symm.trans_eq eq⟩))
  by_cases en : (f t).1 = (f t).2.2
  · exact Observation.rotate (separated_case (Tidal.Ejection.Cycle.flight A) ht hc
      ⟨(Ne.symm eq).trans_eq en,Ne.symm eq⟩)
  exact separated_case A ht hc ⟨eq,en⟩

end ThreeBody.Space.Binary

/-! ## The observable gap and both cusps in the original frame -/
namespace ThreeBody.Space
open Real Tidal.Ejection
variable {M : Masses} {t a b c e : ℝ} {D : Set ℝ} {f : ℝ → Triple3}
  {h v w : ℝ → E}

lemma mass_center (M : Masses) (q : Bodies E) :
    M.total • M.center q = M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2 := by
  rw [Masses.center,smul_inv_smul₀ M.total_pos.ne']

lemma singular_slope (hp : 0 < a) (hz : h t = 0)
    (hl : Tendsto (fun s => ‖h s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 a)) :
    ¬DifferentiableAt ℝ h t := by
  intro hd
  have hh := (hd.hasDerivAt.tendsto_slope.norm.pow 2).mul
    (hd.continuousAt.norm.continuousWithinAt (s := {t}ᶜ)).tendsto
  have hj : Tendsto (fun s => ‖h s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 0) := by
    rw [hz,norm_zero,mul_zero] at hh
    apply hh.congr'
    filter_upwards with s
    rw [slope_def_module,hz,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
    ring
  exact hp.ne (tendsto_nhds_unique hj hl)

lemma cusp (ha : 0 < a) (hb : 0 < b) (hp : 0 < c) (he : v t = w t)
    (hv : DifferentiableAt ℝ (fun s => a • v s + b • w s) t)
    (hl : Tendsto (fun s => ‖w s - v s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 c)) :
    ¬DifferentiableAt ℝ v t ∧ ¬DifferentiableAt ℝ w t := by
  have hs := singular_slope (h := fun s => w s - v s) hp (sub_eq_zero.mpr he.symm) hl
  constructor
  · intro hd
    apply hs
    have hh : (fun s => w s - v s) =
        (fun s => b⁻¹ • ((a • v s + b • w s) - (a+b) • v s)) := by
      funext s
      rw [show a • v s + b • w s - (a+b) • v s = b • (w s - v s) by module,
        inv_smul_smul₀ hb.ne']
    rw [hh]
    exact (hv.sub (hd.const_smul (a+b))).const_smul b⁻¹
  intro hd
  apply hs
  have hh : (fun s => w s - v s) =
      (fun s => a⁻¹ • ((a+b) • w s - (a • v s + b • w s))) := by
    funext s
    rw [show (a+b) • w s - (a • v s + b • w s) = a • (w s - v s) by module,
      inv_smul_smul₀ ha.ne']
  rw [hh]
  exact ((hd.const_smul (a+b)).sub hv).const_smul a⁻¹

lemma pair_diff (G : Physical M e f t) (hd : DifferentiableAt ℝ h t)
    (he : ∀ s, M.total • M.center (f s) = a • v s + b • w s + c • h s) :
    DifferentiableAt ℝ (fun s => a • v s + b • w s) t := by
  have hh : (fun s => a • v s + b • w s) =
      fun s => M.total • M.center (f s) - c • h s := by
    funext s
    rw [he,add_sub_cancel_right]
  rw [hh]
  exact (G.center.const_smul M.total).sub (hd.const_smul c)

theorem Flight.impact₂ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.1 = (f t).2.2) :
    Tendsto (fun u => ‖(f u).2.2 - (f u).2.1‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₂+M.m₃)/2))) := by
  have ne : (f t).1 ≠ (f t).2.1 := by
    intro h
    have k := (A.laws t ht).apart
    simp [Masses.spread,Masses.relative,←ha,←h] at k
  obtain ⟨d,o⟩ := Binary.through A ht ⟨ne,ne.trans_eq ha⟩
  exact o.impact (sub_eq_zero.mpr ha.symm)

theorem Flight.cusp₂ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.1 = (f t).2.2) :
    ¬DifferentiableAt ℝ (fun s => (f s).2.1) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).2.2) t := by
  have G := A.laws t ht
  refine cusp M.h₂ M.h₃ ?_ ha ?_ (A.impact₂ ht ha)
  · exact mul_pos (by norm_num) (div_pos (mul_pos M.grav (add_pos M.h₂ M.h₃)) (by norm_num))
  apply pair_diff (c := M.m₁) G (G.second ha).1
  intro s
  rw [mass_center]
  abel

theorem Flight.impact₁ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).1 = (f t).2.1) :
    Tendsto (fun u => ‖(f u).2.1 - (f u).1‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₁+M.m₂)/2))) := by
  exact (Cycle.flight (Cycle.flight A)).impact₂ ht ha

theorem Flight.cusp₁ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).1 = (f t).2.1) :
    ¬DifferentiableAt ℝ (fun s => (f s).1) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).2.1) t := by
  exact (Cycle.flight (Cycle.flight A)).cusp₂ ht ha

theorem Flight.impact₃ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.2 = (f t).1) :
    Tendsto (fun u => ‖(f u).1 - (f u).2.2‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₃+M.m₁)/2))) := by
  exact (Cycle.flight A).impact₂ ht ha

theorem Flight.cusp₃ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.2 = (f t).1) :
    ¬DifferentiableAt ℝ (fun s => (f s).2.2) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).1) t := by
  exact (Cycle.flight A).cusp₂ ht ha

/-- Differentiability at the launch already excludes binary contact there. -/
theorem MaximalFlight.regular_launch {X V : Triple3} (H : MaximalFlight M X V D f) :
    Sundman.ordinary X := by
  rw [←H.position,ordinary_edges]
  have v := H.velocity.differentiableAt
  have a := H.flight
  exact ⟨fun he => (a.cusp₁ a.origin (sub_eq_zero.mp he).symm).1 v.fst,
    fun he => (a.cusp₂ a.origin (sub_eq_zero.mp he).symm).1 v.snd.fst,
    fun he => (a.cusp₃ a.origin (sub_eq_zero.mp he).symm).1 v.snd.snd⟩

end ThreeBody.Space

/-! ## Equality on the entire lifetime -/

namespace ThreeBody.Space.Signal
open Clock Binary Tidal.LongRange

variable {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t e e' : ℝ}

lemma common_drift (e e' : ℝ) : ∃ C, 0 < C+2*e ∧ 0 < C+2*e' :=
  ⟨1-min (2*e) (2*e'),by linarith [min_le_left (2*e) (2*e')],
    by linarith [min_le_right (2*e) (2*e')]⟩

lemma ordinary_iff (H : Flight M e D f) (ht : t ∈ D) :
    Sundman.ordinary (f t) ↔ DifferentiableAt ℝ (deriv (inertiaAt M f)) t :=
  (observe H ht (C := 1-2*e) (by linarith)).2

theorem same_contacts (H : Flight M e D f) (K : Flight N e' F g)
    (ht : t ∈ D ∩ F) (he : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g) :
    Sundman.ordinary (f t) ↔ Sundman.ordinary (g t) := by
  rw [ordinary_iff H ht.1,ordinary_iff K ht.2]
  exact ⟨fun h => h.congr_of_eventuallyEq he.deriv.symm,
    fun h => h.congr_of_eventuallyEq he.deriv⟩

theorem propagate {s : Set ℝ} {C x : ℝ} {f g : Trace} (hs : IsPreconnected s) (hf : ∀ t ∈ s, Clock.Chart Binary.Path.clocks f C t)
    (hg : ∀ t ∈ s, Clock.Chart Binary.Path.clocks g C t) (hx : x ∈ s) (he : f =ᶠ[𝓝 x] g) :
    ∀ t ∈ s, f =ᶠ[𝓝 t] g := by
  let A := {t : ℝ | f =ᶠ[𝓝 t] g}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr
    fun t h => eventually_eventually_nhds.mpr h
  refine hs.subset_of_closure_inter_subset ho ⟨x,hx,he⟩ ?_
  rintro t ⟨ht,h⟩
  by_cases hu : t ∈ A
  · exact hu
  have hc : t ∈ closure (A \ {t}) := by
    have eq : A \ {t} = A := by
      ext y
      exact ⟨fun j => j.1,fun i => ⟨i,fun he => hu ((show y = t from he) ▸ i)⟩⟩
    rwa [eq]
  exact (hf t h).compare (hg t h) Binary.Path.bound
    ((mem_closure_ne_iff_frequently_within.mp hc).mono fun _ h' =>
      (show f =ᶠ[_] g from h').self_of_nhds)

theorem overlap (H : Flight M e D f) (K : Flight N e' F g) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    ∀ u ∈ D ∩ F, inertiaAt M f =ᶠ[𝓝 u] inertiaAt N g := by
  obtain ⟨C,hc,hc'⟩ := common_drift e e'
  have hs := (H.interval.ordConnected.inter K.interval.ordConnected).isPreconnected
  exact propagate hs (fun _ h => (observe H h.1 hc).1)
    (fun _ h => (observe K h.2 hc').1) ht
    ((observe H ht.1 hc).1.compare (observe K ht.2 hc').1 Binary.Path.bound he)

theorem same_lifetime (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (ht : t ∈ D ∩ F) (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    D = F ∧ ∀ u ∈ D, inertiaAt M f =ᶠ[𝓝 u] inertiaAt N g := by
  have h := overlap H.flight K.flight ht he
  have hd := same_interval H K (fun _ h₀ => (h _ h₀).self_of_nhds)
  exact ⟨hd,fun u hu => h u ⟨hu,hd ▸ hu⟩⟩

/-- The two launch assumptions are retained for compatibility. The proof of
`overlap` applies even if the observations accumulate at a collision. -/
lemma agree_overlap (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (hx : Sundman.ordinary X) (hy : Sundman.ordinary Y) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    ∀ u ∈ D ∩ F, inertiaAt M f =ᶠ[𝓝 u] inertiaAt N g :=
  by
    have _initial := And.intro hx hy
    exact overlap H.flight K.flight ht he

theorem complete_record (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (hx : Sundman.ordinary X) (hy : Sundman.ordinary Y) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    D = F ∧ ∀ u ∈ D, inertiaAt M f =ᶠ[𝓝 u] inertiaAt N g :=
  by
    have _initial := And.intro hx hy
    exact same_lifetime H K ht he

end ThreeBody.Space.Signal

end
end

/-! ## Finite comparisons of complete physical records -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace ThreeBody.Space.Tidal.LongRange.Impact

def chart (p : ℝ → ℝ) (τ u : ℝ) := p (τ + u^3)

def Jet (n : ℕ) (p : ℝ → ℝ) (s : ℝ) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i ≤ n, iteratedDeriv i (chart p s) 0 = iteratedDeriv i (chart q t) 0

end ThreeBody.Space.Tidal.LongRange.Impact

namespace ThreeBody.Space.Signal
open Clock Binary Tidal.LongRange Tidal.LongRange.Impact

variable {M N : Masses} {e e' : ℝ} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ}

theorem ordinary_test :
    ∃ n : ℕ, ∀ {M N : Masses} {e e' : ℝ} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ},
      Flight M e D f → Flight N e' F g → t ∈ D ∩ F →
      Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      (∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t =
        iteratedDeriv i (inertiaAt N g) t) → inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g := by
  obtain ⟨n,hd⟩ := Binary.Path.bound
  refine ⟨n+1,?_⟩
  intro M N e e' D F f g t H K ht hu hv he
  obtain ⟨C,hc,hc'⟩ := common_drift e e'
  obtain ⟨sf,of'⟩ := observe H ht.1 hc
  obtain ⟨sg,og⟩ := observe K ht.2 hc'
  exact sf.physical sg hd (of'.mp hu) (og.mp hv) he

def Common (M N : Masses) (D F : Set ℝ) (f g : ℝ → Triple3) : Prop :=
  D = F ∧ EqOn (inertiaAt M f) (inertiaAt N g) D ∧
    ∀ t ∈ D, Sundman.ordinary (f t) ↔ Sundman.ordinary (g t)

theorem Common.of_samples {X Y V W : Triple3}
    (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (ht : t ∈ D ∩ F) (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    Common M N D F f g := by
  obtain ⟨rfl,h⟩ := same_lifetime H K ht he
  exact ⟨rfl,fun _ u => (h _ u).self_of_nhds,
    fun _ u => same_contacts H.flight K.flight ⟨u,u⟩ (h _ u)⟩

theorem finite_common :
    ∃ n : ℕ, ∀ {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3} {t : ℝ},
      MaximalFlight M X V D f → MaximalFlight N Y W F g →
      t ∈ D ∩ F → Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t = iteratedDeriv i (inertiaAt N g) t) ↔
        Common M N D F f g) := by
  obtain ⟨n,h⟩ := ordinary_test
  refine ⟨n,?_⟩
  intro M N X Y V W D F f g t H K ht ho hp
  constructor
  · intro he
    have eq := h H.flight K.flight ht ho hp he
    exact Common.of_samples H K ht (eq.filter_mono nhdsWithin_le_nhds).frequently
  intro he i _
  have eq : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g :=
    eventually_of_mem (H.flight.isOpen.mem_nhds ht.1) fun _ u => he.2.1 u
  exact eq.iteratedDeriv_eq i

/-- The order is uniform in all parameters. The shared date may be a
contact on either side or on both sides, with arbitrary labels. -/
theorem every_date :
    ∃ n : ℕ, ∀ {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3} {t : ℝ},
      MaximalFlight M X V D f → MaximalFlight N Y W F g → t ∈ D ∩ F →
      (Jet n (inertiaAt M f) t (inertiaAt N g) t ↔ Common M N D F f g) := by
  obtain ⟨n,hd⟩ := Binary.Path.bound
  refine ⟨3*n+3,?_⟩
  intro M N X Y V W D F f g t H K ht
  constructor
  · intro he
    obtain ⟨C,hc,hc'⟩ := common_drift (M.energyOf X V) (N.energyOf Y W)
    have q := (observe H.flight ht.1 hc).1.universal (observe K.flight ht.2 hc').1 hd he
    exact Common.of_samples H K ht (q.filter_mono nhdsWithin_le_nhds).frequently
  intro he i _
  have t' : Tendsto (cube t) (𝓝 0) (𝓝 t) := (cube_map t).le
  have eq : chart (inertiaAt M f) t =ᶠ[𝓝 0] chart (inertiaAt N g) t :=
    t'.eventually (eventually_of_mem (H.flight.isOpen.mem_nhds ht.1) fun _ u => he.2.1 u)
  exact eq.iteratedDeriv_eq i

end ThreeBody.Space.Signal
end
end

/-!
## The scalar and physical definitions of final motion

The universal comparison above is unconditional. Only the corollaries about
a physical final motion take the explicit hypothesis Classifies, which is
the statement of the separate theorem Inertia.reading_iff.
-/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ThreeBody

namespace Sundman

def weight (M : Masses) :=
  M.m₁*M.m₂/M.total + M.m₂*M.m₃/M.total + M.m₁*M.m₃/M.total

def kappa (M : Masses) := M.G*M.total*(weight M)*Real.sqrt (weight M)

end Sundman

namespace Space.Tidal

def gm (M : Masses) := M.G*(M.m₂+M.m₃)

end Space.Tidal
namespace Space.Flyout

def innerMass (M : Masses) : ℝ := M.m₂*M.m₃/(M.m₂+M.m₃)

def outerMass (M : Masses) : ℝ := M.m₁*(M.m₂+M.m₃)/M.total

end Space.Flyout

namespace Space.Tidal.LongRange
open Flyout (innerMass outerMass)
open Sundman (kappa)
namespace Channel

def signature (M : Masses) := innerMass M ^ 3 * (9/2 * gm M)^2

end Channel
namespace Inertia
open Channel (signature)
open Ejection.Cycle (masses)

def Listed (M N : Masses) : Prop := N = M ∨ N = masses M ∨ N = masses (masses M)

def marker (M : Masses) := (M.G*M.total)^2 * outerMass M ^ 3

def Logarithmic (p : ℝ → ℝ) (a b : ℝ) :=
  Tendsto (fun t => (p t-a*t^2)/(2*t*Real.log t)) atTop (𝓝 b)

/-- Cube the centred residual to avoid taking fractional powers. -/
def Fractional (p : ℝ → ℝ) (a c : ℝ) :=
  Tendsto (fun t => (p t-a*t^2)^3 / t^4) atTop (𝓝 c)

def BoundMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, ∃ b > 0, Logarithmic p a b ∧ a*b^2 = marker M

/-- One escape at positive speed and one parabolic pair. -/
def MixedMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, Fractional p a (signature M)

/-- Three distinct velocity limits. -/
def FastMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, ∃ b > 0, Logarithmic p a b ∧ kappa M ^ 2 ≤ a*b^2

/-- Three mutually parabolic separations. -/
def SlowMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ c ≥ (9/2*kappa M)^2, Fractional p 0 c

/-- One parabolic escape from a bounded pair. -/
def DriftMark (M : Masses) (p : ℝ → ℝ) :=
  Fractional p 0 ((9/2)^2 * marker M)

inductive Mode where
  | confined
  | oscillatory
  | hyperbolic
  | parabolic
  | hyperbolicElliptic (mass : ℝ)
  | hyperbolicParabolic (mass : ℝ)
  | parabolicElliptic (mass : ℝ)

inductive UnboundedTrace (M : Masses) (p : ℝ → ℝ) : Mode → Prop where
  | fast : FastMark M p → UnboundedTrace M p .hyperbolic
  | slow : SlowMark M p → UnboundedTrace M p .parabolic
  | bound {N : Masses} : Listed M N → BoundMark N p → UnboundedTrace M p (.hyperbolicElliptic N.m₁)
  | mixed {N : Masses} : Listed M N → MixedMark N p → UnboundedTrace M p (.hyperbolicParabolic N.m₁)
  | drift {N : Masses} : Listed M N → DriftMark N p → UnboundedTrace M p (.parabolicElliptic N.m₁)

def Limited (p : ℝ → ℝ) := ∃ a : ℝ, ∀ᶠ t in atTop, p t ≤ a

def Visits (p : ℝ → ℝ) :=
  ∃ b : ℝ, ∀ R T : ℝ, ∃ s > T, ∃ t > s, R < p s ∧ p t ≤ b

def Reading (M : Masses) (p : ℝ → ℝ) (m : Mode) : Prop :=
  (m = .confined ∧ Limited p) ∨ (m = .oscillatory ∧ Visits p) ∨
    (Tendsto p atTop atTop ∧ UnboundedTrace M p m)

end Inertia
end Space.Tidal.LongRange
end ThreeBody

namespace ThreeBody.Space

namespace Burrau

def pair (P : Triple3) : E := P.2.2-P.2.1

end Burrau

namespace Tidal.Detection
open Burrau

def innerRadius (P : Triple3) := ‖pair P‖

end Tidal.Detection

namespace Tidal.BoundedPair
open Detection

def lengthAt (f : ℝ → Triple3) (t : ℝ) := innerRadius (f t)

end Tidal.BoundedPair

namespace Tidal.Ejection

def diameter (P : Triple3) := max ‖P.2.1-P.1‖ (max ‖P.2.2-P.2.1‖ ‖P.2.2-P.1‖)

end Tidal.Ejection

namespace Tidal.LongRange.Inertia
open BoundedPair (lengthAt)
open Ejection (diameter)
local notation "rot" => Ejection.Cycle.next

def spanAt (f : ℝ → Triple3) (t : ℝ) := diameter (f t)

inductive Pace where
  | tight
  | slow
  | fast

/-- The middle test only needs divergence and vanishing average speed. -/
def Shows (f : ℝ → Triple3) : Pace → Prop
  | .tight => ∃ b : ℝ, ∀ᶠ t in atTop, lengthAt f t ≤ b
  | .slow => Tendsto (lengthAt f) atTop atTop ∧
      Tendsto (fun t => lengthAt f t/t) atTop (𝓝 0)
  | .fast => ∃ b > 0, ∀ᶠ t in atTop, b*t ≤ lengthAt f t

def pattern (M : Masses) : Pace → Pace → Pace → Option Mode
  | .fast, .fast, .fast => some .hyperbolic
  | .slow, .slow, .slow => some .parabolic
  | .tight, .fast, .fast => some (.hyperbolicElliptic M.m₁)
  | .fast, .tight, .fast => some (.hyperbolicElliptic M.m₂)
  | .fast, .fast, .tight => some (.hyperbolicElliptic M.m₃)
  | .slow, .fast, .fast => some (.hyperbolicParabolic M.m₁)
  | .fast, .slow, .fast => some (.hyperbolicParabolic M.m₂)
  | .fast, .fast, .slow => some (.hyperbolicParabolic M.m₃)
  | .tight, .slow, .slow => some (.parabolicElliptic M.m₁)
  | .slow, .tight, .slow => some (.parabolicElliptic M.m₂)
  | .slow, .slow, .tight => some (.parabolicElliptic M.m₃)
  | _, _, _ => none

def Distances (M : Masses) (f : ℝ → Triple3) (m : Mode) : Prop :=
  ∃ i j k, Shows f i ∧ Shows (rot f) j ∧ Shows (rot (rot f)) k ∧
    pattern M i j k = some m

def Fate (M : Masses) (f : ℝ → Triple3) (m : Mode) : Prop :=
  (m = .confined ∧ ∃ b, ∀ t ≥ 0, spanAt f t ≤ b) ∨
    (m = .oscillatory ∧ Visits (spanAt f)) ∨
    (Tendsto (spanAt f) atTop atTop ∧ Distances M f m)

end Tidal.LongRange.Inertia
end ThreeBody.Space

namespace ThreeBody.Space.Tidal.LongRange.Inertia
open Set
def Classifies : Prop :=
  ∀ {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3},
    MaximalFlight M Q V D f → Ici 0 ⊆ D →
      ∀ m, Reading M (inertiaAt M f) m ↔ Fate M f m
end ThreeBody.Space.Tidal.LongRange.Inertia
end
end

/-! ## A final motion depends only on the tail of the size record -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Inertia

variable {M : Masses} {p q : ℝ → ℝ} {m : Mode}

lemma Reading.tail (a : Reading M p m) (h : p =ᶠ[atTop] q) : Reading M q m := by
  rcases a with ⟨rfl,b,e⟩ | ⟨rfl,b,e⟩ | ⟨large,a⟩
  · exact .inl ⟨rfl,b,(h.and e).mono fun _ v => v.1 ▸ v.2⟩
  · obtain ⟨B,hB⟩ := eventually_atTop.mp h
    refine .inr (.inl ⟨rfl,b,?_⟩)
    intro R T
    obtain ⟨s,hs,t,ht,x,y⟩ := e R (max T B)
    obtain ⟨u,v⟩ := max_lt_iff.mp hs
    exact ⟨s,u,t,ht,(hB s v.le) ▸ x,(hB t (v.trans ht).le) ▸ y⟩
  refine .inr (.inr ⟨large.congr' h,?_⟩)
  have log {a b} (r : Logarithmic p a b) : Logarithmic q a b := by
    unfold Logarithmic at *
    exact r.congr' (h.mono fun t e => by rw [e])
  have frac {a b} (r : Fractional p a b) : Fractional q a b := by
    unfold Fractional at *
    exact r.congr' (h.mono fun t e => by rw [e])
  cases a with
  | fast v =>
    obtain ⟨x,hx,y,hy,r,z⟩ := v
    exact .fast ⟨x,hx,y,hy,log r,z⟩
  | slow v =>
    obtain ⟨x,hx,r⟩ := v
    exact .slow ⟨x,hx,frac r⟩
  | bound l v =>
    obtain ⟨x,hx,y,hy,r,z⟩ := v
    exact .bound l ⟨x,hx,y,hy,log r,z⟩
  | mixed l v =>
    obtain ⟨x,hx,r⟩ := v
    exact .mixed l ⟨x,hx,frac r⟩
  | drift l v => exact .drift l (frac v)

theorem reading_tail_iff (h : p =ᶠ[atTop] q) :
    Reading M p m ↔ Reading M q m :=
  ⟨fun x => x.tail h,fun x => x.tail h.symm⟩

end ThreeBody.Space.Tidal.LongRange.Inertia
end
end

/-! ## Consequences for the seven alternatives for final motion

On a complete future at common masses and gravity, the implication from
the scalar history to the final motion is exactly the existing readout
theorem. It does not enter the finite-order comparison.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal
open Tidal.LongRange Tidal.LongRange.Inertia
variable {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ}

/-- The domains agree, as do the size and every regular versus binary decision.
With common masses and gravity we can also compare all seven final motions. -/
structure SameRecord (M N : Masses) (D F : Set ℝ) (f g : ℝ → Triple3) : Prop where
  lifetime : D = F
  size : EqOn (inertiaAt M f) (inertiaAt N g) D
  encounters : ∀ t ∈ D, Sundman.ordinary (f t) ↔ Sundman.ordinary (g t)
  outcome : M = N → Ici 0 ⊆ D → ∀ m, Fate M f m ↔ Fate N g m

variable (reading_iff : Classifies)
include reading_iff

lemma same_outcome (H : MaximalFlight M X V D f) (K : MaximalFlight M Y W D g)
    (hd : Ici 0 ⊆ D) (he : EqOn (inertiaAt M f) (inertiaAt M g) D) (m : Mode) :
    Fate M f m ↔ Fate M g m := by
  rw [←reading_iff H hd m,←reading_iff K hd m]
  exact reading_tail_iff ((eventually_ge_atTop 0).mono fun _ ht => he (hd ht))


lemma complete_iff (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g) :
    Common M N D F f g ↔ SameRecord M N D F f g := by
  refine ⟨?_,fun h => ⟨h.lifetime,h.size,h.encounters⟩⟩
  rintro ⟨rfl,h,k⟩
  refine ⟨rfl,h,k,?_⟩
  rintro rfl hd
  exact same_outcome reading_iff H K hd h

/-- The common accumulation time may itself be a binary contact.
The observations need not include that time or lie on both sides of it. -/
theorem from_samples (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (hx : Sundman.ordinary X) (hy : Sundman.ordinary Y) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ u in 𝓝[≠] t, inertiaAt M f u = inertiaAt N g u) : SameRecord M N D F f g := by
  obtain ⟨rfl,h⟩ := complete_record H K hx hy ht he
  exact (complete_iff reading_iff H K).mp ⟨rfl,fun _ u => (h _ u).self_of_nhds,
    fun _ u => same_contacts H.flight K.flight ⟨u,u⟩ (h _ u)⟩

/-- One order works for all positive masses, gravitational constants and ordinary
launches in space. Even the observation time may be any shared ordinary time.
There is no claim that this order is small or that distinct motions can be
distinguished from the scalar size alone. -/
theorem finite_record :
    ∃ n : ℕ, ∀ {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3} {t : ℝ},
      MaximalFlight M X V D f → MaximalFlight N Y W F g →
      Sundman.ordinary X → Sundman.ordinary Y → t ∈ D ∩ F →
      Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t =
        iteratedDeriv i (inertiaAt N g) t) ↔ SameRecord M N D F f g) := by
  obtain ⟨n,h⟩ := finite_common
  refine ⟨n,?_⟩
  intro M N X Y V W D F f g t H K _ _ ht ho hp
  exact (h H K ht ho hp).trans (complete_iff reading_iff H K)

end ThreeBody.Space.Signal

namespace ThreeBody.Space.Tidal.LongRange.Impact
variable {t : ℝ} {n : ℕ}

namespace Double

/-- Any regular launch and its maximal solution, defined at the date
of the measurement. No collision or escape assumption. -/
structure Trial (t : ℝ) where
  mass : Masses
  start : Triple3
  speed : Triple3
  life : Set ℝ
  path : ℝ → Triple3
  valid : MaximalFlight mass start speed life path
  inside : t∈life

namespace Trial

variable (x y : Trial t)

def size := inertiaAt x.mass x.path
def hit := ¬Sundman.ordinary (x.path t)
def agrees (n : ℕ) := Jet n x.size t y.size t

end Trial
end Double

namespace ContactSeries.Lift
open Double (Trial)

def Controls (n : ℕ) : Prop :=
  ∀ {t : ℝ} (x y : Trial t), x.hit →
    (x.agrees y n ↔ Signal.SameRecord x.mass y.mass x.life y.life x.path y.path)

/-- Use exactly the same clock at every instant. Both the time and
the type of event are unrestricted. Neither motion needs to be known
to encounter a collision. -/
def Universal (n : ℕ) : Prop :=
  ∀ {t : ℝ} (x y : Trial t),
    x.agrees y n ↔ Signal.SameRecord x.mass y.mass x.life y.life x.path y.path

lemma Universal.contact (h : Universal n) : Controls n := fun x y _ => h x y

variable (reading_iff : Inertia.Classifies)
include reading_iff

theorem universal : ∃ n, Universal n := by
  obtain ⟨m,h⟩ := Signal.every_date
  refine ⟨m,?_⟩
  intro t x y
  exact (h x.valid y.valid ⟨x.inside,y.inside⟩).trans (Signal.complete_iff reading_iff x.valid y.valid)

theorem bound : ∃ n, Controls n := by
  obtain ⟨m,h⟩ := universal reading_iff
  exact ⟨m,h.contact⟩

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
end
end
