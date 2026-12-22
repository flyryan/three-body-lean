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

/-! # A finite test for zeros of a differential equation

Let a real observable and its derivatives be evaluations of a single sequence
in a Noetherian ring. Beyond some fixed order, the next derivative is a linear
combination of the preceding ones with locally bounded coefficients. A
mean-value estimate propagates zeros. No analyticity is required.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Clock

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

/-! ## From a cluster of zeros to equality near the point -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Clock

variable {t : ℝ} {f g : ℝ → ℝ}

def Rate (t : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s

lemma at_zero (h : ∃ᶠ s in 𝓝[≠] t, f s = 0) (c : ContinuousAt f t) : f t = 0 := by
  by_contra b
  exact h ((c.eventually_ne b).filter_mono nhdsWithin_le_nhds)

lemma rolle (h : ∃ᶠ s in 𝓝[≠] t, f s = 0) (r : Rate t f g) :
    ∃ᶠ s in 𝓝[≠] t, g s = 0 := by
  have ht := at_zero h r.self_of_nhds.continuousAt
  intro hn
  obtain ⟨a,b,h0,h1⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((eventually_nhdsWithin_iff.mp hn).and r)
  have between {i j : ℝ} (hi : i ∈ Ioo a b) (hj : j ∈ Ioo a b) (l : i < j)
      (e : f i = f j) (side : t = i ∨ t = j) : False := by
    have hc : Icc i j ⊆ Ioo a b :=
      fun _ hs => ⟨hi.1.trans_le hs.1,hs.2.trans_lt hj.2⟩
    obtain ⟨u,hu,hg⟩ := exists_hasDerivAt_eq_zero (f' := g) l
      (fun _ hs => (h1 (hc hs)).2.continuousAt.continuousWithinAt) e
      (fun _ hs => (h1 (hc (Ioo_subset_Icc_self hs))).2)
    have hne : u ≠ t := by
      rcases side with rfl|rfl
      · exact hu.1.ne'
      · exact hu.2.ne
    exact (h1 (hc (Ioo_subset_Icc_self hu))).1 hne hg
  have hr : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo a b :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0)
  obtain ⟨s,e,hs,hn⟩ := (h.and_eventually (hr.and eventually_mem_nhdsWithin)).exists
  rcases lt_or_gt_of_ne (show s ≠ t from hn) with l|l
  · exact between hs h0 l (e.trans ht.symm) (.inr rfl)
  exact between h0 hs l (ht.trans e.symm) (.inl rfl)

variable {R : Type} [CommRing R] [IsNoetherianRing R]
  {p : ℝ → R →+* ℝ} {u : ℕ → R}

/-- Two different choices of initial data can be compared by taking
the difference of the observables in the product state space. -/
theorem accumulation
    (hc : ∀ b, ContinuousAt (fun s => p s b) t)
    (hd : ∀ i, Rate t (fun s => p s (u i)) (fun s => p s (u (i+1))))
    (h : ∃ᶠ s in 𝓝[≠] t, p s (u 0) = 0) :
    ∀ᶠ s in 𝓝 t, p s (u 0) = 0 := by
  obtain ⟨n,hn⟩ := relation u
  have hz (i : ℕ) : ∃ᶠ s in 𝓝[≠] t, p s (u i) = 0 := by
    induction i with
    | zero => exact h
    | succ i ih => exact rolle ih (hd i)
  exact test hn hc (fun i _ => hd i) (fun i _ => at_zero (hz i) (hc (u i)))

end Clock
end
end

/-! ## Finitely many observables closed under differentiation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Clock

abbrev Trace := ℝ → ℝ

/-- The functions are sampled on one real time axis. Their derivatives
need to agree with the indicated polynomials only near the observation. -/
def Closed (t : ℝ) (S : Set Trace) : Prop :=
  ∀ f ∈ S, ∃ g ∈ Algebra.adjoin ℝ S, Rate t f g

def Observable (t : ℝ) (f : Trace) : Prop :=
  ∃ S : Set Trace, S.Finite ∧ Closed t S ∧ f ∈ Algebra.adjoin ℝ S

variable {t : ℝ} {f g : Trace} {S T : Set Trace}

lemma Closed.union (hs : Closed t S) (ht : Closed t T) : Closed t (S ∪ T) := by
  rintro k (a|b)
  · obtain ⟨u,h,e⟩ := hs k a
    exact ⟨u,Algebra.adjoin_mono subset_union_left h,e⟩
  obtain ⟨u,h,e⟩ := ht k b
  exact ⟨u,Algebra.adjoin_mono subset_union_right h,e⟩

lemma Observable.sub (hf : Observable t f) (hg : Observable t g) :
    Observable t (f-g) := by
  obtain ⟨S,s,hs,e⟩ := hf
  obtain ⟨T,u,ht,h⟩ := hg
  exact ⟨S ∪ T,s.union u,hs.union ht,(Algebra.adjoin ℝ _).sub_mem
    (Algebra.adjoin_mono subset_union_left e) (Algebra.adjoin_mono subset_union_right h)⟩

lemma Closed.next (hs : Closed t S) (f : Trace) (hf : f ∈ Algebra.adjoin ℝ S) :
    ∃ g ∈ Algebra.adjoin ℝ S, Rate t f g := by
  let A := Algebra.adjoin ℝ S
  induction hf using Algebra.adjoin_induction with
  | mem y h => exact hs _ h
  | algebraMap c => exact ⟨0,A.zero_mem,Eventually.of_forall (fun u => hasDerivAt_const u c)⟩
  | add x y _ _ ix iy =>
    obtain ⟨u,p,d⟩ := ix
    obtain ⟨v,q,e⟩ := iy
    refine ⟨u+v,A.add_mem p q,?_⟩
    exact (d.and e).mono fun _ h => h.1.add h.2
  | mul x y hx hy ix iy =>
    obtain ⟨u,p,d⟩ := ix
    obtain ⟨v,q,e⟩ := iy
    refine ⟨u*y+x*v,A.add_mem (A.mul_mem p hy) (A.mul_mem hx q),?_⟩
    exact (d.and e).mono fun _ h => h.1.mul h.2

theorem Observable.identity (hf : Observable t f) (hz : ∃ᶠ s in 𝓝[≠] t, f s = 0) :
    ∀ᶠ s in 𝓝 t, f s = 0 := by
  obtain ⟨S,fin,hs,h⟩ := hf
  let A := Algebra.adjoin ℝ S
  let _ : Algebra.FiniteType ℝ A := Algebra.FiniteType.adjoin_of_finite fin
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℝ A
  have step (v : A) : ∃ w : A, Rate t v.val w.val := by
    obtain ⟨w,hw,r⟩ := hs.next _ v.property
    exact ⟨⟨w,hw⟩,r⟩
  let p : ℝ → A →+* ℝ := fun s => (Pi.evalRingHom (fun _ : ℝ => ℝ) s).comp A.val.toRingHom
  let u : ℕ → A := Nat.rec ⟨f,h⟩ (fun _ v => (step v).choose)
  have hc (b : A) : ContinuousAt (fun s => p s b) t :=
    (step b).choose_spec.self_of_nhds.continuousAt
  exact accumulation (u := u) hc (fun i => (step (u i)).choose_spec) hz

theorem Observable.compare (hf : Observable t f) (hg : Observable t g)
    (h : ∃ᶠ s in 𝓝[≠] t, f s = g s) : f =ᶠ[𝓝 t] g := by
  have hh := (hf.sub hg).identity (h.mono fun _ e => sub_eq_zero.mpr e)
  exact hh.mono fun _ e => sub_eq_zero.mp e

end Clock
end
end

/-! ## Using the same clock for both records -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Clock

def pace (y : Trace) (c : ℝ) : Trace := fun t => deriv y t / 2 + c*t

/-- Physical time, expressed as a function of half the derivative plus a drift,
belongs locally to an algebra generated by finitely many differentiable
functions with polynomial differential equations. -/
structure Chart (y : Trace) (c a : ℝ) : Prop where
  smooth : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ y x
  cont : ContinuousAt (pace y c) a
  inverse : ∃ p : Trace, Observable (pace y c a) p ∧
    (∀ᶠ t in 𝓝 a, p (pace y c t) = t) ∧ (∀ᶠ s in 𝓝 (pace y c a), pace y c (p s) = s)

variable {f g : Trace} {c a : ℝ}

/-- Local inversion preserves the identity property at a cluster. -/
lemma invert {u v p q : Trace} (hu : ContinuousAt u a) (hv : ContinuousAt v a)
    (hp : Observable (u a) p) (hq : Observable (v a) q)
    (l : ∀ᶠ t in 𝓝 a, p (u t) = t) (m : ∀ᶠ t in 𝓝 a, q (v t) = t)
    (k : ∀ᶠ y in 𝓝 (v a), v (q y) = y)
    (e : ∃ᶠ x in 𝓝[≠] a, u x = v x) : u =ᶠ[𝓝 a] v := by
  have h₀ : u a = v a :=
    sub_eq_zero.mp (at_zero (f := u-v) (t := a) (e.mono fun _ h => sub_eq_zero.mpr h) (hu.sub hv))
  rw [←h₀] at hq k
  have ht : Tendsto u (𝓝[≠] a) (𝓝[≠] (u a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [eventually_mem_nhdsWithin,l.filter_mono nhdsWithin_le_nhds] with t hn he
    intro h
    exact hn (show t = a from he.symm.trans ((congrArg p h).trans l.self_of_nhds))
  have hh : p =ᶠ[𝓝 (u a)] q := by
    apply hp.compare hq
    apply ht.frequently
    refine (e.and_eventually ((l.and m).filter_mono nhdsWithin_le_nhds)).mono ?_
    rintro t ⟨h,d,b⟩
    exact d.trans ((congrArg q h).trans b).symm
  filter_upwards [hu.eventually hh,hu.eventually k,l] with t h b d
  rwa [←h,d,eq_comm] at b

lemma Chart.compare (hf : Chart f c a) (hg : Chart g c a)
    (e : ∃ᶠ x in 𝓝[≠] a, f x = g x) : f =ᶠ[𝓝 a] g := by
  have h : Rate a (f-g) (deriv f-deriv g) :=
    (hf.smooth.and hg.smooth).mono fun _ u => u.1.hasDerivAt.sub u.2.hasDerivAt
  have z : ∃ᶠ x in 𝓝[≠] a, (f-g) x = 0 := e.mono fun _ q => sub_eq_zero.mpr q
  have d : ∃ᶠ x in 𝓝[≠] a, pace f c x = pace g c x := by
    refine (rolle z h).mono ?_
    intro x hx
    have : deriv f x = deriv g x := sub_eq_zero.mp hx
    rw [pace,pace,this]
  obtain ⟨p,hp,lp,_⟩ := hf.inverse
  obtain ⟨q,hq,lq,rq⟩ := hg.inverse
  have hd : deriv f =ᶠ[𝓝 a] deriv g := by
    filter_upwards [invert hf.cont hg.cont hp hq lp lq rq d] with x hx
    unfold pace at hx
    linarith
  obtain ⟨i,j,ha,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hd.and (hf.smooth.and hg.smooth))
  have he : f a = g a := sub_eq_zero.mp (at_zero (f := f-g) (t := a) z h.self_of_nhds.continuousAt)
  have eq : EqOn f g (Ioo i j) := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun _ hx => (hi hx).2.1.differentiableWithinAt)
    (fun _ hx => (hi hx).2.2.differentiableWithinAt)
    (fun _ hx => (hi hx).1) ha he
  exact eventually_of_mem (isOpen_Ioo.mem_nhds ha) (fun _ hx => eq hx)

end Clock
end
end

/-! ## Reparameterization at an isolated singularity -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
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

/-! ## Polynomial derivatives after a change of parameter -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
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

abbrev generated (S : Set Trace) := Algebra.adjoin ℝ S

lemma polynomials {T : Set Trace} (h : f ∈ generated S)
    (k : ∀ u ∈ S, u ∘ p ∈ T) : f ∘ p ∈ generated T := by
  change f ∈ Algebra.adjoin ℝ S at h
  induction h using Algebra.adjoin_induction with
  | mem _ hu => exact Algebra.subset_adjoin (k _ hu)
  | algebraMap c => exact (generated T).algebraMap_mem c
  | add _ _ _ _ hl hr => exact (generated T).add_mem hl hr
  | mul _ _ _ _ hl hr => exact (generated T).mul_mem hl hr

lemma cont (hs : ∀ x ∈ S, ContinuousAt x a)
    (h : f ∈ generated S) : ContinuousAt f a := by
  change f ∈ Algebra.adjoin ℝ S at h
  induction h using Algebra.adjoin_induction with
  | mem _ hx => exact hs _ hx
  | algebraMap c => exact continuousAt_const
  | add _ _ _ _ hl hr => exact hl.add hr
  | mul _ _ _ _ hl hr => exact hl.mul hr

def Law (a : ℝ) (d : Trace) (A : Subalgebra ℝ Trace) (f : Trace) : Prop :=
  ∃ g ∈ A, Scaled a d f g

lemma Inverse.observed (hi : Inverse w d p a)
    (fin : S.Finite) (hs : ∀ x ∈ S, ContinuousAt x a)
    (hd : ∀ x ∈ S, Law a d (generated S) x) (h : f ∈ generated S) :
    Observable (w a) (f ∘ p) := by
  let T := (fun u : Trace => u ∘ p) '' S
  have lift {k} (hk : k ∈ generated S) : k ∘ p ∈ generated T :=
    polynomials hk (fun _ hx => ⟨_,hx,rfl⟩)
  refine ⟨T,fin.image _,?_,lift h⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,ry⟩ := hd x hx
  exact ⟨_,lift hy,ry.recover hi (hs _ hx) (Clock.cont hs hy)⟩

/-- Only the finitely many displayed generators require differential
checks. In particular one can include the physical time as a generator. -/
theorem locate {c : ℝ} (hc : ∀ᶠ x in 𝓝 a, ContinuousAt (pace f c) x)
    (hf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (hr : ∀ᶠ x in 𝓝[≠] a, 0 < d x ∧ HasDerivAt (pace f c) (d x)⁻¹ x)
    (fin : S.Finite) (hs : ∀ x ∈ S, ContinuousAt x a)
    (hd : ∀ x ∈ S, Law a d (generated S) x)
    (ht : (fun x : ℝ => x) ∈ generated S) :
    Chart f c a := by
  obtain ⟨p,hp⟩ := inverse hc hr
  exact ⟨hf,hc.self_of_nhds,p,hp.observed fin hs hd ht,hp.left,hp.right⟩

end Clock
end
end

/-! # Newtonian motions and their maximal intervals -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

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

end
end

/-! ## Continuity of the spectator velocity -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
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
end
end

/-! ## One isolated pair

A is the spectator. Use X = C − B and Y = A − (b B + c C)/(b+c).
At a contact of B and C, only the limiting direction D of X is needed.
There is no change of spatial or time units. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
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
end
end

/-! ## Radial and vector equations -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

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
end
end

/-! ## The matching limits -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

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

/-- Cubing H and squaring the result gives the two-thirds law
without choosing an auxiliary time, a root of the gap, or a plane. -/
theorem Through.impact (h : P.Through a) (hx : P.X a = 0) :
    Tendsto (fun t => P.r t^3 / (t-a)^2) (𝓝[≠] a) (𝓝 (9*(P.k/2))) := by
  have k := P.k_pos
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
end
end

/-! ## The observable clock -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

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

/-! ## Polynomial right hand sides -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

/-- A scalar expression, or three scalar expressions, in the algebra A. -/
def Term (A : Subalgebra ℝ Trace) (f : Trace) := f ∈ A
def Triple (A : Subalgebra ℝ Trace) (X : Vector) :=
  ∀ i, Term A (fun s => X s i)

variable {A : Subalgebra ℝ Trace} {u v d : Trace} {X Y : Vector}

lemma number {c : ℝ} : Term A (fun _ => c) := A.algebraMap_mem c
lemma Term.add (h : Term A u) (g : Term A v) : Term A (fun s => u s + v s) :=
  A.add_mem h g
lemma Term.sub (h : Term A u) (g : Term A v) : Term A (fun s => u s - v s) :=
  A.sub_mem h g
lemma Term.mul (h : Term A u) (g : Term A v) : Term A (fun s => u s * v s) :=
  A.mul_mem h g
lemma Term.power (h : Term A u) (n : ℕ) : Term A (fun s => u s ^ n) :=
  A.pow_mem h n
lemma Term.div (h : Term A u) (c : ℝ) : Term A (fun s => u s / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul number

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

lemma vector_law (g : Triple A Y)
    (e : ∀ᶠ t in 𝓝[≠] a, ∃ v, HasDerivAt X v t ∧ d t • v = Y t) (i : Fin 3) :
    Law a d A (fun s => X s i) := by
  refine ⟨_,g i,?_⟩
  filter_upwards [e] with t ht
  obtain ⟨v,hv,q⟩ := ht
  exact ⟨_,project hv i,congrArg (fun x : E => x i) q⟩

lemma inverse_law (f : Triple A X) (g : Triple A Y)
    (p : Term A (fun s => ‖X s‖⁻¹))
    (e : ∀ᶠ t in 𝓝[≠] a, X t ≠ 0 ∧ ∃ v, HasDerivAt X v t ∧ d t • v = Y t) :
    Law a d A (fun s => ‖X s‖⁻¹) := by
  refine ⟨_,(number (c := -1)).mul ((p.power 3).mul (f.dot g)),?_⟩
  filter_upwards [e] with t ht
  obtain ⟨hn,v,hv,q⟩ := ht
  refine ⟨_,reciprocal_rate hv hn,?_⟩
  rw [←q,real_inner_smul_right]
  ring

end ThreeBody.Space.Binary.Path
end
end

/-! ## A finite set of generators -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

def block (X : Vector) := Set.range fun i : Fin 3 => fun s => X s i

/-- The new state has 21 coordinates, counting physical time itself. -/
def entries (P : Path) (C : ℝ) : Set Trace :=
  insert (fun s => s) (insert P.r (insert P.H (insert P.u (insert P.z (insert (P.scale C)
    (block P.X ∪ (block P.Y ∪ (block P.p ∪ (block P.w ∪ block P.T)))))))))

lemma finite (P : Path) (C : ℝ) : (P.entries C).Finite := by
  unfold entries block
  repeat' apply Set.Finite.insert
  exact (Set.finite_range _).union ((Set.finite_range _).union ((Set.finite_range _).union
    ((Set.finite_range _).union (Set.finite_range _))))

lemma rows {C : ℝ} {T : Trace → Prop} :
    (∀ x ∈ P.entries C, T x) ↔
    T (fun s => s) ∧ T P.r ∧ T P.H ∧ T P.u ∧ T P.z ∧ T (P.scale C) ∧
    (∀ i, T (fun s => P.X s i)) ∧ (∀ i, T (fun s => P.Y s i)) ∧
    (∀ i, T (fun s => P.p s i)) ∧ (∀ i, T (fun s => P.w s i)) ∧
    (∀ i, T (fun s => P.T s i)) := by
  simp only [entries,block,Set.forall_mem_insert,Set.forall_mem_union,Set.forall_mem_range]

variable {C : ℝ} {A : Subalgebra ℝ Trace}

lemma Through.continuous_entries (h : P.Through a) (hc : 0 < C+2*P.e) :
    ∀ x ∈ P.entries C, ContinuousAt x a :=
  rows.mpr ⟨continuousAt_id,h.r,h.H,h.data.2.2.1,h.data.2.2.2,h.scale hc,
    at_coord h.x,at_coord h.y.continuousAt,at_coord h.p,at_coord h.w,at_coord h.T⟩

lemma Through.factor (_h : P.Through a) (hc : 0 < C+2*P.e)
    (r : Term A P.r) (u : Term A P.u) (z : Term A P.z) (l : Term A (P.scale C))
    (hr : Law a (P.speed C) A P.r) (hu : Law a (P.speed C) A P.u)
    (hz : Law a (P.speed C) A P.z) : Law a (P.speed C) A (P.scale C) := by
  obtain ⟨R,hR,eR⟩ := hr
  obtain ⟨U,hU,eU⟩ := hu
  obtain ⟨Z,hZ,eZ⟩ := hz
  have aR : Term A R := hR
  have aU : Term A U := hU
  have aZ : Term A Z := hZ
  have pu : Term A P.U := number.mul ((number.mul u).add (number.mul z))
  let g := fun t => P.M.G*P.M.m₁*(P.M.m₂*U t+P.M.m₃*Z t)
  have pg : Term A g := number.mul ((number.mul aU).add (number.mul aZ))
  let D := fun t => C+2*P.e+P.U t
  have pd : Term A D := number.add pu
  refine ⟨_,(number (c := -1)).mul ((l.power 2).mul ((aR.mul pd).add (r.mul pg))),?_⟩
  filter_upwards [eR,eU,eZ] with t rt ut zt
  obtain ⟨v,dv,er⟩ := rt
  obtain ⟨w,dw,eu⟩ := ut
  obtain ⟨y,dy,ez⟩ := zt
  have dU := ((dw.const_mul P.M.m₂).add (dy.const_mul P.M.m₃)).const_mul (P.M.G*P.M.m₁)
  have dd := (dv.mul (dU.const_add (C+2*P.e))).const_add (P.μ*P.k)
  refine ⟨_,dd.inv (P.denom hc t).ne',?_⟩
  unfold D g
  rw [←er,←eu,←ez]
  simp only [Path.scale,Path.U,Pi.add_apply,Pi.mul_apply,div_eq_mul_inv,inv_pow]
  ring

end ThreeBody.Space.Binary.Path
end
end

/-! ## The reparameterized system -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

/-- Only scaled derivatives of the generators need to be substituted. -/
lemma Through.fields (h : P.Through a) {C : ℝ} (hc : 0 < C+2*P.e)
    {A : Subalgebra ℝ Trace} (gen : ∀ x ∈ P.entries C, Term A x) :
    ∀ x ∈ P.entries C, Law a (P.speed C) A x := by
  obtain ⟨_,r,H,u,z,l,X,Y,p,w,B⟩ := rows.mp gen
  have x : Triple A P.X := X
  have y : Triple A P.Y := Y
  have tp : Triple A P.p := p
  have tw : Triple A P.w := w
  have tT : Triple A P.T := B
  have d : Term A (P.speed C) := r.mul l
  have R : Triple A P.R := y.add (number.smul x)
  have S : Triple A P.S := y.sub (number.smul x)
  have F : Triple A P.F := number.smul (((z.power 3).smul S).sub ((u.power 3).smul R))
  have Q : Triple A P.Q := number.smul
    (((number.mul (u.power 3)).smul R).add ((number.mul (z.power 3)).smul S))
  have U : Term A P.U := number.mul ((number.mul u).add (number.mul z))
  have E : Term A P.h := by
    unfold Path.h
    simp only [← real_inner_self_eq_norm_sq]
    exact ((number.add U).sub ((number.mul (tw.dot tw)).div 2)).div P.μ
  have s (t : ℝ) : P.speed C t • P.v t = P.scale C t • P.p t := by
    rw [speed,Path.p,mul_comm,smul_smul]
  have ur : Law a (P.speed C) A P.u := by
    refine inverse_law R ((d.smul tw).add ((number (c := P.c)).smul (l.smul tp))) u ?_
    filter_upwards [h.near] with t o
    refine ⟨o.second,_,o.y.add (o.x.const_smul P.c),?_⟩
    rw [smul_add,smul_comm (P.speed C t) P.c,s]
  have zr : Law a (P.speed C) A P.z := by
    refine inverse_law S ((d.smul tw).sub ((number (c := P.b)).smul (l.smul tp))) z ?_
    filter_upwards [h.near] with t o
    refine ⟨o.third,_,o.y.sub (o.x.const_smul P.b),?_⟩
    rw [smul_sub,smul_comm (P.speed C t) P.b,s]
  have rr : Law a (P.speed C) A P.r := by
    refine ⟨_,l.mul H,?_⟩
    filter_upwards [h.near] with t o
    refine ⟨_,o.radial,?_⟩
    have := o.pos
    unfold speed
    field_simp
  refine rows.mpr ⟨⟨_,d,?_⟩,rr,?_,ur,zr,h.factor hc r u z l rr ur zr,?_,?_,?_,?_,?_⟩
  · exact Eventually.of_forall fun t => ⟨1,hasDerivAt_id' t,mul_one _⟩
  · refine ⟨_,l.mul ((number (c := P.k)).add (r.mul
      (((number (c := 2)).mul E).add (x.dot F)))),?_⟩
    filter_upwards [h.near] with t o
    refine ⟨_,o.H_rate,?_⟩
    have := o.pos
    unfold speed
    field_simp
    ring
  · exact vector_law (l.smul tp) (h.near.mono fun t o => ⟨_,o.x,s t⟩)
  · exact vector_law (d.smul tw) (h.near.mono fun _ o => ⟨_,o.y,rfl⟩)
  · refine vector_law (l.smul (tT.add ((r.power 2).smul F))) ?_
    filter_upwards [h.near] with t o
    refine ⟨_,o.p_rate,?_⟩
    rw [smul_smul,speed,mul_comm,inv_mul_cancel_left₀ o.pos.ne']
  · exact vector_law (d.smul Q) (h.near.mono fun _ o => ⟨_,o.outer,rfl⟩)
  refine vector_law (l.smul
    (((((number (c := 2)).mul E).add (x.dot F)).smul tp).add ((r.mul H).smul F))) ?_
  filter_upwards [h.near] with t o
  refine ⟨_,o.T_rate,?_⟩
  simp only [speed,Path.p]
  module

lemma Through.chart (h : P.Through a) {C : ℝ} (hc : 0 < C+2*P.e) :
    Clock.Chart P.I C a := by
  have g : ∀ x ∈ P.entries C, Term (generated (P.entries C)) x :=
    fun _ h => Algebra.subset_adjoin h
  exact Clock.locate (h.local_laws.mono fun _ h => h.pace_cont _)
    (h.local_laws.mono fun _ h => h.dI.differentiableAt) (h.fast hc)
    (P.finite C) (h.continuous_entries hc) (h.fields hc g) (rows.mp g).1

end ThreeBody.Space.Binary.Path
end
end

/-! ## Reading a contact from the scalar observation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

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
  have hd : ContinuousAt (P.speed C) (p s) := by
    change ContinuousAt (P.speed C) (p (pace P.I C a))
    rw [hi.left.self_of_nhds]
    exact h.r.mul (h.scale hc)
  have hp : HasDerivAt p 0 s := by
    have hq := Clock.removable hi.cont (hd.comp hi.cont) hi.rate
    simpa only [Function.comp_apply,hi.left.self_of_nhds,speed,Path.r,hx,norm_zero,zero_mul] using hq
  have hw : DifferentiableAt ℝ (pace P.I C) (p s) := by
    change DifferentiableAt ℝ _ (p (pace P.I C a))
    rw [hi.left.self_of_nhds]
    exact (h₂.div_const 2).add (differentiableAt_id.const_mul C)
  have hc' : HasDerivAt (fun s => s) (deriv (pace P.I C) (p s) * 0) s :=
    (hw.hasDerivAt.comp s hp).congr_of_eventuallyEq (hi.right.mono fun _ e => e.symm)
  have := hc'.unique (hasDerivAt_id' s)
  simp at this

end ThreeBody.Space.Binary.Path
end
end

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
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
  rw [Masses.energyOf,spread,Masses.energyOf]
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
end
end

/-! # Determining the lifetime by continuity at a total collision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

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

end
end

/-! ## From the particle variables to the two relative coordinates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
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
end
end

/-! ## Recognizing an ordinary date -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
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
  rw [Masses.energyOf,size,potential (e := e) (d := d),←vx,←vy] at he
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
  Chart (inertiaAt M f) C t ∧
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
end
end

/-! ## The observable gap and both cusps in the original frame -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal.Ejection
variable {M : Masses} {a b c e t : ℝ} {D : Set ℝ} {f : ℝ → Triple3}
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
end
end

/-! ## Equality on the entire lifetime -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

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

theorem propagate {s : Set ℝ} {C x : ℝ} {f g : Trace} (hs : IsPreconnected s) (hf : ∀ t ∈ s, Clock.Chart f C t)
    (hg : ∀ t ∈ s, Clock.Chart g C t) (hx : x ∈ s) (he : f =ᶠ[𝓝 x] g) :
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
  exact (hf t h).compare (hg t h)
    ((mem_closure_ne_iff_frequently_within.mp hc).mono fun _ h' =>
      (show f =ᶠ[_] g from h').self_of_nhds)

theorem overlap (H : Flight M e D f) (K : Flight N e' F g) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    ∀ u ∈ D ∩ F, inertiaAt M f =ᶠ[𝓝 u] inertiaAt N g := by
  obtain ⟨C,hc,hc'⟩ := common_drift e e'
  have hs := (H.interval.ordConnected.inter K.interval.ordConnected).isPreconnected
  exact propagate hs (fun _ h => (observe H h.1 hc).1)
    (fun _ h => (observe K h.2 hc').1) ht
    ((observe H ht.1 hc).1.compare (observe K ht.2 hc').1 he)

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

/-! # The 26 scalar generators for the enlarged Newtonian phase space -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace

/-- Three masses and the gravitational constant travel with the phase point.
Neither center nor momentum nor energy is assumed fixed. -/
structure Point where
  M : Masses
  Q : Triple3
  V : Triple3

def sample (M : Masses) (f : ℝ → Triple3) (t : ℝ) : Point :=
  ⟨M,f t,deriv f t⟩

def ab (s : Triple3) := s.2.1-s.1
def bc (s : Triple3) := s.2.2-s.2.1
def ac (s : Triple3) := s.2.2-s.1

abbrev ScalarFn := Point → ℝ
abbrev VectorFn := Point → E

def components (v : VectorFn) : Set ScalarFn := range (fun i : Fin 3 => fun z => v z i)

def generators : Set ScalarFn :=
  {fun z => z.M.m₁, fun z => z.M.m₂, fun z => z.M.m₃, fun z => z.M.G,
   fun z => z.M.total⁻¹, fun z => ‖ab z.Q‖⁻¹, fun z => ‖bc z.Q‖⁻¹, fun z => ‖ac z.Q‖⁻¹} ∪
  components (fun z => z.Q.1) ∪ components (fun z => z.Q.2.1) ∪
  components (fun z => z.Q.2.2) ∪ components (fun z => z.V.1) ∪
  components (fun z => z.V.2.1) ∪ components (fun z => z.V.2.2)

lemma generators_finite : generators.Finite := by
  unfold generators components
  repeat' first | apply Set.Finite.union | apply Set.Finite.insert
  all_goals first | apply Set.finite_singleton | apply Set.finite_range

def ringOf := Algebra.adjoin ℝ generators

def Poly (h : ScalarFn) : Prop := h ∈ ringOf

def Vec (u : VectorFn) : Prop := ∀ i : Fin 3, Poly (fun z => u z i)

lemma base {h : ScalarFn} (hh : h ∈ generators) : Poly h :=
  Algebra.subset_adjoin hh

lemma coords {v : VectorFn} (hv : components v ⊆ generators) : Vec v :=
  fun i => base (hv ⟨i,rfl⟩)

end ThreeBody.Space.Signal
end
end

/-! # Arithmetic and Euclidean operations inside the algebra -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}

lemma Poly.const (c : ℝ) : Poly (fun _ => c) := ringOf.algebraMap_mem c

lemma Poly.add (hs : Poly s) (hu : Poly u) : Poly (fun z => s z + u z) :=
  ringOf.add_mem hs hu

lemma Poly.sub (hs : Poly s) (hu : Poly u) : Poly (fun z => s z - u z) :=
  ringOf.sub_mem hs hu

lemma Poly.neg (hs : Poly s) : Poly (fun z => -s z) :=
  ringOf.neg_mem hs

lemma Poly.mul (hs : Poly s) (hu : Poly u) : Poly (fun z => s z * u z) :=
  ringOf.mul_mem hs hu

lemma Poly.pow (hs : Poly s) (n : ℕ) : Poly (fun z => s z ^ n) :=
  ringOf.pow_mem hs n

lemma Vec.add (hv : Vec v) (hw : Vec w) : Vec (fun z => v z + w z) :=
  fun i => (hv i).add (hw i)

lemma Vec.sub (hv : Vec v) (hw : Vec w) : Vec (fun z => v z - w z) :=
  fun i => (hv i).sub (hw i)

lemma Vec.neg (hv : Vec v) : Vec (fun z => -v z) :=
  fun i => (hv i).neg

lemma Vec.scale (hs : Poly s) (hv : Vec v) : Vec (fun z => s z • v z) :=
  fun i => hs.mul (hv i)

lemma Vec.dot (hv : Vec v) (hw : Vec w) : Poly (fun z => ⟪v z,w z⟫) := by
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  exact (((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2))

lemma Vec.force (hv : Vec v) (hi : Poly (fun z => ‖v z‖⁻¹)) :
    Vec (fun z => pull (v z)) := by
  simpa only [pull,inv_pow] using Vec.scale (hi.pow 3) hv

end ThreeBody.Space.Signal
end
end

/-! # Mass, distance and coordinate generators -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace

lemma Poly.m₁ : Poly (fun z => z.M.m₁) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.m₂ : Poly (fun z => z.M.m₂) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.m₃ : Poly (fun z => z.M.m₃) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.grav : Poly (fun z => z.M.G) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.scale : Poly (fun z => z.M.total⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.invAB : Poly (fun z => ‖ab z.Q‖⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.invBC : Poly (fun z => ‖bc z.Q‖⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.invAC : Poly (fun z => ‖ac z.Q‖⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Vec.qA : Vec (fun z => z.Q.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.qB : Vec (fun z => z.Q.2.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.qC : Vec (fun z => z.Q.2.2) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.vA : Vec (fun z => z.V.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.vB : Vec (fun z => z.V.2.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.vC : Vec (fun z => z.V.2.2) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

end ThreeBody.Space.Signal
end
end

/-! # The observable and all accelerations belong to the algebra -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace

lemma positions_ab : Vec (fun z => ab z.Q) := Vec.qB.sub Vec.qA
lemma positions_bc : Vec (fun z => bc z.Q) := Vec.qC.sub Vec.qB
lemma positions_ac : Vec (fun z => ac z.Q) := Vec.qC.sub Vec.qA

lemma signal : Poly (fun z => z.M.spread z.Q) := by
  simp only [Masses.spread,Masses.relative,div_eq_mul_inv]
  exact ((((Poly.m₁.mul Poly.m₂).mul Poly.scale).mul
      (positions_ab.dot positions_ab)).add (((Poly.m₂.mul Poly.m₃).mul Poly.scale).mul
      (positions_bc.dot positions_bc))).add (((Poly.m₁.mul Poly.m₃).mul Poly.scale).mul
      (positions_ac.dot positions_ac))

lemma forceA : Vec (fun z => (z.M.accel z.Q).1) :=
  Vec.scale Poly.grav ((Vec.scale Poly.m₂ (positions_ab.force Poly.invAB)).add
    (Vec.scale Poly.m₃ (positions_ac.force Poly.invAC)))

lemma forceB : Vec (fun z => (z.M.accel z.Q).2.1) :=
  Vec.scale Poly.grav ((Vec.scale Poly.m₃ (positions_bc.force Poly.invBC)).sub
    (Vec.scale Poly.m₁ (positions_ab.force Poly.invAB)))

lemma forceC : Vec (fun z => (z.M.accel z.Q).2.2) :=
  Vec.scale Poly.grav ((Vec.scale Poly.m₁ (positions_ac.force Poly.invAC)).neg.sub
    (Vec.scale Poly.m₂ (positions_bc.force Poly.invBC)))

end ThreeBody.Space.Signal
end
end

/-! # Ordinary derivative rules for the three coordinates and inverse distances -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace

variable {M : Masses} {f : ℝ → Triple3} {e t : ℝ}

lemma inverse_rate {r : ℝ → E} {v : E} (hr : HasDerivAt r v t) (h : r t ≠ 0) :
    HasDerivAt (fun u => ‖r u‖⁻¹) (-⟪r t,v⟫*(‖r t‖⁻¹)^3) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hd := hr.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  convert! hd.inv hn using 1
  rw [inv_pow]
  field_simp

lemma projected {v : E} {r : ℝ → E} (h : HasDerivAt r v t) (i : Fin 3) :
    HasDerivAt (fun u => r u i) (v i) t :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt t h

lemma by_body {w : Triple3} (h : HasDerivAt f w t) :
    HasDerivAt (fun u => (f u).1) w.1 t ∧
    HasDerivAt (fun u => (f u).2.1) w.2.1 t ∧
    HasDerivAt (fun u => (f u).2.2) w.2.2 t := by
  have hh := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hh,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hh⟩

end ThreeBody.Space.Signal
end
end

/-! # Closure under time differentiation reduces to the generator rules -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

/-- One expression for the derivative, simultaneously at every regular point. -/
def Rate (s u : ScalarFn) : Prop :=
  ∀ ⦃M : Masses⦄ ⦃f : ℝ → Triple3⦄ ⦃e t : ℝ⦄, Physical M e f t →
    Sundman.ordinary (f t) →
      HasDerivAt (fun y => s (sample M f y)) (u (sample M f t)) t

def Closed (s : ScalarFn) : Prop := ∃ u, Poly u ∧ Rate s u

lemma Closed.parameter (h : Masses → ℝ) : Closed (fun z => h z.M) :=
  ⟨_,Poly.const 0,fun {M _ _ t} _ _ => hasDerivAt_const t (h M)⟩

lemma Closed.add (hs : Closed s) (hu : Closed u) :
    Closed (s+u) := by
  obtain ⟨p,hp,hr⟩ := hs
  obtain ⟨q,hq,ht⟩ := hu
  exact ⟨_,hp.add hq,fun {_ _ _ _} H ho => (hr H ho).add (ht H ho)⟩

lemma Closed.mul (hs : Poly s) (hu : Poly u) (hr : Closed s) (ht : Closed u) :
    Closed (s*u) := by
  obtain ⟨p,hp,hr⟩ := hr
  obtain ⟨q,hq,ht⟩ := ht
  exact ⟨_,(hp.mul hu).add (hs.mul hq),fun {_ _ _ _} H ho =>
    (hr H ho).mul (ht H ho)⟩

lemma closure (b : ∀ s ∈ generators, Closed s) (h : Poly u) : Closed u := by
  change u ∈ Algebra.adjoin ℝ generators at h
  induction h using Algebra.adjoin_induction with
  | mem y hy => exact b y hy
  | algebraMap a => exact Closed.parameter (fun _ => a)
  | add _ _ _ _ hr ht => exact hr.add ht
  | mul _ _ hs hu hr ht => exact Closed.mul hs hu hr ht

end ThreeBody.Space.Signal
end
end

/-! # The ordinary Newtonian equations preserve the algebra -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

lemma inverseAB : Closed (fun z => ‖ab z.Q‖⁻¹) := by
  refine ⟨_,(positions_ab.dot (Vec.vB.sub Vec.vA)).neg.mul (Poly.invAB.pow 3),?_⟩
  intro M f e t H ho
  obtain ⟨ha,hb,_⟩ := by_body (H.regular ho).2.1.hasDerivAt
  exact inverse_rate (hb.sub ha) ((ordinary_edges _).mp ho).1

lemma inverseBC : Closed (fun z => ‖bc z.Q‖⁻¹) := by
  refine ⟨_,(positions_bc.dot (Vec.vC.sub Vec.vB)).neg.mul (Poly.invBC.pow 3),?_⟩
  intro M f e t H ho
  obtain ⟨_,hb,hc⟩ := by_body (H.regular ho).2.1.hasDerivAt
  exact inverse_rate (hc.sub hb) ((ordinary_edges _).mp ho).2.1

lemma inverseAC : Closed (fun z => ‖ac z.Q‖⁻¹) := by
  refine ⟨_,(positions_ac.dot (Vec.vC.sub Vec.vA)).neg.mul (Poly.invAC.pow 3),?_⟩
  intro M f e t H ho
  obtain ⟨ha,_,hc⟩ := by_body (H.regular ho).2.1.hasDerivAt
  apply inverse_rate (hc.sub ha)
  exact sub_ne_zero.mpr (sub_ne_zero.mp ((ordinary_edges _).mp ho).2.2).symm

lemma generator_rate (u : ScalarFn) (h : u ∈ generators) : Closed u := by
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff,
    components,mem_range,or_assoc] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|
    ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact Closed.parameter (fun M => M.m₁)
  · exact Closed.parameter (fun M => M.m₂)
  · exact Closed.parameter (fun M => M.m₃)
  · exact Closed.parameter (fun M => M.G)
  · exact Closed.parameter (fun M => M.total⁻¹)
  · exact inverseAB
  · exact inverseBC
  · exact inverseAC
  · exact ⟨_,Vec.vA i,fun {_ _ _ _} H ho =>
      projected (by_body (H.regular ho).2.1.hasDerivAt).1 i⟩
  · exact ⟨_,Vec.vB i,fun {_ _ _ _} H ho =>
      projected (by_body (H.regular ho).2.1.hasDerivAt).2.1 i⟩
  · exact ⟨_,Vec.vC i,fun {_ _ _ _} H ho =>
      projected (by_body (H.regular ho).2.1.hasDerivAt).2.2 i⟩
  · exact ⟨_,forceA i,fun {_ _ _ _} H ho => projected (by_body (H.regular ho).2.2).1 i⟩
  · exact ⟨_,forceB i,fun {_ _ _ _} H ho => projected (by_body (H.regular ho).2.2).2.1 i⟩
  · exact ⟨_,forceC i,fun {_ _ _ _} H ho => projected (by_body (H.regular ho).2.2).2.2 i⟩

theorem Poly.closed (h : Poly s) : Closed s := closure generator_rate h

end ThreeBody.Space.Signal
end
end

/-! # Every ordinary derivative of the scalar record is a polynomial observable -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

open Tidal.LongRange (inertiaAt)
variable {D : Set ℝ}

lemma next_exists (a : ringOf) : ∃ b : ringOf, Rate a b := by
  obtain ⟨b,hb,hd⟩ := Poly.closed (show Poly a from a.property)
  exact ⟨⟨b,hb⟩,hd⟩

def jet : ℕ → ringOf
  | 0 => ⟨_,signal⟩
  | n+1 => (next_exists (jet n)).choose

lemma jet_step (n : ℕ) : Rate (jet n) (jet (n+1)) :=
  (next_exists (jet n)).choose_spec

theorem derivative_near (H : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (f t)) (n : ℕ) :
    iteratedDeriv n (inertiaAt M f) =ᶠ[𝓝 t] fun y => (jet n).val (sample M f y) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact EventuallyEq.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    filter_upwards [H.isOpen.mem_nhds ht,Sundman.ordinary_near (H.laws t ht).cont ho] with y hy hr
    exact (jet_step n (H.laws y hy) hr).deriv

end ThreeBody.Space.Signal
end
end

/-! ## A uniform ordinary comparison

The sequence belongs to one fixed algebra of functions on pairs of ordinary
states. Its value and the comparison order are independent of any choice
of analytic continuation. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace ThreeBody.Space.Signal
open Tidal.LongRange

variable {M N : Masses} {f g : ℝ → Triple3} {D F : Set ℝ} {t e e' : ℝ}

variable {U V : Type} {s : Set (U → ℝ)} {S : Set (V → ℝ)}

lemma pullback {q : V → U} (g : ∀ y ∈ s, y ∘ q ∈ S) {v : U → ℝ}
    (h : v ∈ Algebra.adjoin ℝ s) : v ∘ q ∈ Algebra.adjoin ℝ S := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (g x hx)
  | algebraMap r => exact (Algebra.adjoin ℝ S).algebraMap_mem r
  | add x y _ _ hx hy => exact (Algebra.adjoin ℝ S).add_mem hx hy
  | mul x y _ _ hx hy => exact (Algebra.adjoin ℝ S).mul_mem hx hy

lemma local_cont (H : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t))
    {p : ScalarFn} (hp : p ∈ generators) :
    ContinuousAt (fun s => p (sample M f s)) t :=
  (generator_rate p hp).choose_spec.2 (H.laws t ht) ho |>.continuousAt

lemma sample_rate (H : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (f t)) (i : ℕ) :
    Clock.Rate t (fun s => (jet i).val (sample M f s))
      (fun s => (jet (i+1)).val (sample M f s)) := by
  filter_upwards [H.near ht,Sundman.ordinary_near (H.laws t ht).cont ho] with s h o
  exact jet_step i h o

theorem ordinary_test :
    ∃ n : ℕ, ∀ {M N : Masses} {e e' : ℝ} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ},
      Flight M e D f → Flight N e' F g → t ∈ D ∩ F →
      Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      (∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t =
        iteratedDeriv i (inertiaAt N g) t) → inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g := by
  let S : Set (Point × Point → ℝ) :=
    (fun v => v ∘ Prod.fst) '' generators ∪ (fun v => v ∘ Prod.snd) '' generators
  have hf : S.Finite := (generators_finite.image _).union (generators_finite.image _)
  let A := Algebra.adjoin ℝ S
  let _ : Algebra.FiniteType ℝ A := Algebra.FiniteType.adjoin_of_finite hf
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℝ A
  let δ (i : ℕ) : A := ⟨fun p => (jet i).val p.1 - (jet i).val p.2,
    A.sub_mem (pullback (q:=Prod.fst) (fun v hv => Or.inl ⟨v,hv,rfl⟩) (jet i).property)
      (pullback (q:=Prod.snd) (fun v hv => Or.inr ⟨v,hv,rfl⟩) (jet i).property)⟩
  obtain ⟨n,hn⟩ := Clock.relation δ
  refine ⟨n,?_⟩
  intro M N e e' D F f g t H K ht hu hv he
  let q := fun s => (sample M f s, sample N g s)
  let p (s) := (Pi.evalRingHom (fun _ : Point × Point => ℝ) (q s)).comp A.val.toRingHom
  have hc (b : A) : ContinuousAt (fun s => p s b) t := by
    obtain ⟨b,hb⟩ := b
    change ContinuousAt (fun s => b (q s)) t
    change b ∈ Algebra.adjoin ℝ S at hb
    induction hb using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with ⟨u,uh,rfl⟩|⟨v,vh,rfl⟩
      · exact local_cont H ht.1 hu uh
      exact local_cont K ht.2 hv vh
    | algebraMap c => exact continuousAt_const
    | add _ _ _ _ x y => exact x.add y
    | mul _ _ _ _ x y => exact x.mul y
  have h₀ (i) (hi : i ≤ n) : p t (δ i) = 0 :=
    sub_eq_zero.mpr ((derivative_near H ht.1 hu i).self_of_nhds.symm.trans
      ((he i hi).trans (derivative_near K ht.2 hv i).self_of_nhds))
  have hd (i) (_hi : i ≤ n) :
      ∀ᶠ s in 𝓝 t, HasDerivAt (fun y => p y (δ i)) (p s (δ (i+1))) s :=
    ((sample_rate H ht.1 hu i).and (sample_rate K ht.2 hv i)).mono fun _ h => h.1.sub h.2
  exact (Clock.test hn hc hd h₀).mono fun _ h => sub_eq_zero.mp h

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

end ThreeBody.Space.Signal
end
end
