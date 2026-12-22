module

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
