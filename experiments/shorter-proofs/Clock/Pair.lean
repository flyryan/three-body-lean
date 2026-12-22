module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith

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

abbrev Trace := ℝ → ℝ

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

/-! # A regular forced pair

There are two vectors p,T and three scalars r,H,h. The position x is
recovered by a linear combination with a fixed denominator k. All the
constraints on the pair reduce to the three entries of a Gram matrix.
No dimension, energy sign, or nonzero angular momentum is required.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Clock

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Pair (E : Type) where
  k : ℝ
  pos : 0 < k
  p : ℝ → E
  T : ℝ → E
  r : ℝ → ℝ
  H : ℝ → ℝ
  h : ℝ → ℝ
  F : ℝ → E

namespace Pair

variable (P : Pair E)

def x (s : ℝ) := P.k⁻¹ • (P.H s • P.p s - P.r s • P.T s)
def A (s : ℝ) := 2 * P.h s + ⟪P.x s,P.F s⟫
def v (s : ℝ) := (P.r s)⁻¹ • P.p s

structure At (s : ℝ) : Prop where
  dr : HasDerivAt P.r (P.H s) s
  dH : HasDerivAt P.H (P.k + P.r s * P.A s) s
  dh : HasDerivAt P.h ⟪P.p s,P.F s⟫ s
  dp : HasDerivAt P.p (P.T s + P.r s^2 • P.F s) s
  dT : HasDerivAt P.T (P.A s • P.p s + (P.r s * P.H s) • P.F s) s

abbrev Triple := ℝ × ℝ × ℝ

def error (s : ℝ) : Triple :=
  (⟪P.p s,P.p s⟫ - 2 * P.r s * (P.h s * P.r s + P.k),
   ⟪P.p s,P.T s⟫ - P.H s * (2 * P.h s * P.r s + P.k),
   ⟪P.T s,P.T s⟫ - 2 * P.h s * P.H s^2 - P.k^2)

def system (a : ℝ) : Triple → Triple
  | (d,e,f) => (2*e, f + a*d, 2*a*e)

variable {P} {s a : ℝ}

lemma position (P : Pair E) (s : ℝ) :
    P.k • P.x s = P.H s • P.p s - P.r s • P.T s := by
  rw [x,smul_smul,mul_inv_cancel₀ P.pos.ne',one_smul]

lemma At.dx (o : P.At s) : HasDerivAt P.x (P.p s) s := by
  have u := (o.dH.smul o.dp).sub (o.dr.smul o.dT)
  have h : HasDerivAt (fun t => P.H t • P.p t - P.r t • P.T t) (P.k • P.p s) s := by
    convert! u using 1
    module
  have dh := h.const_smul P.k⁻¹
  rw [smul_smul,inv_mul_cancel₀ P.pos.ne',one_smul] at dh
  exact dh

lemma work (P : Pair E) (s : ℝ) :
    P.k * ⟪P.x s,P.F s⟫ =
      P.H s * ⟪P.p s,P.F s⟫ - P.r s * ⟪P.T s,P.F s⟫ := by
  rw [← real_inner_smul_left,position,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left]

/-- The first order system for the defects is homogeneous. -/
lemma At.linear (o : P.At s) :
    HasDerivAt P.error (system (P.A s) (P.error s)) s := by
  have D := (o.dp.inner ℝ o.dp).sub ((o.dr.const_mul 2).mul ((o.dh.mul o.dr).add_const P.k))
  have J := (o.dp.inner ℝ o.dT).sub
    (o.dH.mul (((o.dh.const_mul 2).mul o.dr).add_const P.k))
  have Q := ((o.dT.inner ℝ o.dT).sub ((o.dh.const_mul 2).mul (o.dH.pow 2))).sub_const (P.k^2)
  convert! D.prodMk (J.prodMk Q) using 1
  simp only [system,error,A,Pi.mul_apply,Pi.pow_apply,Prod.mk.injEq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (P.p s) (P.F s),
    real_inner_comm (P.T s) (P.F s),real_inner_comm (P.p s) (P.T s)]
  constructor
  · ring
  constructor
  · linear_combination -P.r s * P.work s
  · linear_combination -2 * P.H s * P.work s

lemma system_bound {A C : ℝ} (c : 1 ≤ C) (h : ‖A‖ ≤ C) (q : Triple) :
    ‖system A q‖ ≤ 2 * C * ‖q‖ := by
  obtain ⟨d,e,f⟩ := q
  let M := ‖(d,e,f)‖
  have u : ‖d‖ ≤ M ∧ ‖e‖ ≤ M ∧ ‖f‖ ≤ M := by
    have hq : max ‖d‖ (max ‖e‖ ‖f‖) ≤ M := by simp [M,Prod.norm_def]
    simpa only [max_le_iff] using hq
  have v : M ≤ C * M := le_mul_of_one_le_left (norm_nonneg _) c
  have w (b : ℝ) (hb : ‖b‖ ≤ M) : ‖A * b‖ ≤ C * M :=
    (norm_mul_le _ _).trans (mul_le_mul h hb (norm_nonneg _) ((norm_nonneg _).trans h))
  change ‖(2*e,f+A*d,2*A*e)‖ ≤ 2*C*M
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  have l : ‖2*e‖ ≤ 2*C*M := by
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (u.2.1.trans v) (by norm_num)
  refine ⟨l,?_,?_⟩
  · rw [mul_assoc (2:ℝ) C M,two_mul (C*M)]
    exact (norm_add_le _ _).trans (add_le_add (u.2.2.trans v) (w _ u.1))
  rw [mul_assoc,mul_assoc (2:ℝ) C,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (w _ u.2.1) (by norm_num)

/-- A single Gram condition propagates through a zero of r. -/
theorem preserve (o : ∀ᶠ s in 𝓝 a, P.At s) (h : ContinuousAt P.F a)
    (e : P.error a = 0) : ∀ᶠ s in 𝓝 a, P.error s = 0 := by
  have ac : ContinuousAt P.A a := (o.self_of_nhds.dh.continuousAt.const_mul 2).add
    (o.self_of_nhds.dx.continuousAt.inner h)
  have c := norm_nonneg (P.A a)
  have b : ∀ᶠ s in 𝓝 a, ‖P.A s‖ < ‖P.A a‖ + 1 :=
    ac.norm.eventually (gt_mem_nhds (lt_add_one _))
  exact small_interval (C := 2 * (‖P.A a‖ + 1)) (by positivity) e
    (o.mono fun _ hs => hs.linear)
    (b.mono fun _ hs => system_bound (by linarith) hs.le _)

end Pair
end Clock
end
end

/-! ## Recovery in physical time away from contact -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Clock.Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Pair E} {a s : ℝ} {D : E}

/-- Initial data for an ordinary point consist of a unit direction, a positive
length, and an arbitrary velocity. -/
lemma ordinary_start {u : E} (n : ‖D‖ = 1) (r : 0 < P.r a)
    (p : P.p a = P.r a • u) (H : P.H a = P.r a * ⟪D,u⟫)
    (h : P.h a = ‖u‖^2 / 2 - P.k / P.r a)
    (z : P.T a = P.H a • u - P.k • D) :
    P.error a = 0 ∧ P.x a = P.r a • D ∧ P.v a = u := by
  refine ⟨?_,?_,?_⟩
  · change P.error a = (0,0,0)
    simp only [error,p,z,h,H,Prod.mk.injEq,
      inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm D u]
    simp only [real_inner_self_eq_norm_sq,n]
    constructor
    · field_simp
      ring
    constructor <;> field_simp <;> ring
  · apply smul_right_injective E P.pos.ne'
    change P.k • P.x a = P.k • P.r a • D
    rw [P.position,p,z]
    module
  rw [v,p,smul_smul,inv_mul_cancel₀ r.ne',one_smul]

lemma gram (e : P.error s = 0) :
    ‖P.p s‖^2 = 2 * P.r s * (P.h s * P.r s + P.k) ∧
    ⟪P.p s,P.T s⟫ = P.H s * (2 * P.h s * P.r s + P.k) ∧
    ‖P.T s‖^2 = 2 * P.h s * P.H s^2 + P.k^2 := by
  change P.error s = (0,0,0) at e
  simp only [error,Prod.mk.injEq,sub_eq_zero,real_inner_self_eq_norm_sq] at e
  exact ⟨e.1,e.2.1,by linarith only [e.2.2]⟩

lemma length_sq (e : P.error s = 0) : ‖P.x s‖^2 = P.r s^2 := by
  have hn := congrArg (fun y : E => ⟪y,y⟫) (P.position s)
  obtain ⟨d,j,f⟩ := gram e
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (P.p s) (P.T s)] at hn
  simp only [real_inner_self_eq_norm_sq,d,j,f] at hn
  apply mul_left_cancel₀ (pow_ne_zero 2 P.pos.ne')
  linear_combination hn

lemma length (e : P.error s = 0) (r : 0 < P.r s) : ‖P.x s‖ = P.r s := by
  have t := congrArg Real.sqrt (length_sq e)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq r.le] using t

lemma energy (e : P.error s = 0) (r : 0 < P.r s) :
    ‖P.v s‖^2 / 2 - P.k / ‖P.x s‖ = P.h s := by
  rw [v,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr r.le),mul_pow,
      (gram e).1,length e r]
  field_simp
  ring

/-- The variable w is the inverse of physical time, so w' = 1/r. -/
theorem At.newton {w : ℝ → ℝ} {t : ℝ} (o : P.At (w t)) (e : P.error (w t) = 0)
    (r : 0 < P.r (w t)) (d : HasDerivAt w (P.r (w t))⁻¹ t) :
    HasDerivAt (P.x ∘ w) (P.v (w t)) t ∧
    HasDerivAt (P.v ∘ w) ((-P.k / ‖P.x (w t)‖^3) • P.x (w t) + P.F (w t)) t := by
  refine ⟨o.dx.scomp t d,?_⟩
  have k := P.pos
  rw [length e r]
  convert! ((o.dr.inv r.ne').smul o.dp).scomp t d using 1
  simp only [Pi.inv_apply,x]
  match_scalars <;> field_simp

end Clock.Pair
end
end

/-! ## The two sides of an isolated contact -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Clock.Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Pair E} {a s : ℝ} {D : E}

/-- No initial velocity is specified. The free value h(a) records
the finite part of the energy. -/
structure Start (P : Pair E) (a : ℝ) (D : E) : Prop where
  unit : ‖D‖ = 1
  r : P.r a = 0
  H : P.H a = 0
  p : P.p a = 0
  T : P.T a = P.k • D

namespace Start

variable (z : P.Start a D)

include z

lemma valid : P.error a = 0 := by
  change P.error a = (0,0,0)
  simp only [error,z.r,z.H,z.p,z.T,real_inner_smul_left,real_inner_smul_right]
  simp [z.unit,sq]

lemma first (o : P.At a) :
    Tendsto (slope P.p a) (𝓝[≠] a) (𝓝 (P.k • D)) ∧
    Tendsto (slope P.H a) (𝓝[≠] a) (𝓝 P.k) := by
  simpa [z.r,z.T] using And.intro (hasDerivAt_iff_tendsto_slope.mp o.dp)
    (hasDerivAt_iff_tendsto_slope.mp o.dH)

/-- The radial second-order limit needs only first derivatives. -/
lemma quadratic (o : P.At a) (e : ∀ᶠ s in 𝓝 a, P.error s = 0) :
    Tendsto (fun s => P.r s / (s-a)^2) (𝓝[≠] a) (𝓝 (P.k/2)) := by
  have k := P.pos
  have cand : ContinuousAt (fun s => 2 * (P.h s * P.r s + P.k)) a :=
    continuousAt_const.mul ((o.dh.continuousAt.mul o.dr.continuousAt).add continuousAt_const)
  have den : Tendsto (fun s => 2 * (P.h s * P.r s + P.k)) (𝓝[≠] a) (𝓝 (2*P.k)) := by
    simpa [z.r] using (cand.continuousWithinAt (s := {a}ᶜ)).tendsto
  have h := (((z.first o).1.norm.pow 2).div den (by positivity))
  rw [norm_smul,Real.norm_of_nonneg k.le,z.unit,mul_one,
    show P.k^2/(2*P.k) = P.k/2 by field_simp] at h
  refine h.congr' ?_
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,
    den.eventually_ne (show 2*P.k ≠ 0 by positivity)] with s he hd
  change 2 * (P.h s * P.r s + P.k) ≠ 0 at hd
  rw [Pi.div_apply,slope_def_module,z.p,sub_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,(gram he).1]
  rw [div_eq_iff hd,inv_pow,div_eq_mul_inv]
  ring

lemma positive (o : P.At a) (e : ∀ᶠ s in 𝓝 a, P.error s = 0) :
    ∀ᶠ s in 𝓝[≠] a, 0 < P.r s := by
  have b := (z.quadratic o e).eventually (lt_mem_nhds (half_pos P.pos))
  filter_upwards [b,eventually_mem_nhdsWithin] with s h hs
  exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero (sub_ne_zero.mpr (show s ≠ a from hs)))).mp h

lemma direction (o : P.At a) (e : ∀ᶠ s in 𝓝 a, P.error s = 0) :
    Tendsto (fun s => (P.r s)⁻¹ • P.x s) (𝓝[≠] a) (𝓝 D) := by
  have k := P.pos
  obtain ⟨p,H⟩ := z.first o
  have q := H.div (z.quadratic o e) (half_pos k).ne'
  have u := ((q.smul p).sub (o.dT.continuousAt.continuousWithinAt (s := {a}ᶜ)).tendsto).const_smul P.k⁻¹
  rw [z.T,show P.k⁻¹ • ((P.k/(P.k/2)) • P.k • D - P.k • D) = D by
    match_scalars
    field_simp
    ring] at u
  refine u.congr' ?_
  filter_upwards [z.positive o e,eventually_mem_nhdsWithin] with s hr hs
  have ns := sub_ne_zero.mpr (show s ≠ a from hs)
  rw [Pi.div_apply,slope_def_field,slope_def_module,z.H,z.p,sub_zero,sub_zero,x]
  match_scalars <;> field_simp

/-- The physical clock τ may have zero derivative at the contact. Away
from it the recovered velocity and acceleration satisfy Newton's law.
The same unit vector is approached from either side. -/
theorem physical (o : ∀ᶠ s in 𝓝 a, P.At s) (h : ContinuousAt P.F a)
    {τ : ℝ → ℝ} (w : ∀ᶠ s in 𝓝 a, HasDerivAt τ (P.r s) s) :
    ∃ u : ℝ → ℝ, Inverse τ (fun s => (P.r s)⁻¹) u a ∧
      ContinuousAt (P.x ∘ u) (τ a) ∧ P.x (u (τ a)) = 0 ∧
      Tendsto (fun t => ‖P.x (u t)‖⁻¹ • P.x (u t)) (𝓝[≠] (τ a)) (𝓝 D) ∧
      ∀ᶠ t in 𝓝[≠] (τ a), 0 < ‖P.x (u t)‖ ∧
        ‖P.v (u t)‖^2 / 2 - P.k / ‖P.x (u t)‖ = P.h (u t) ∧
        HasDerivAt (P.x ∘ u) (P.v (u t)) t ∧
        HasDerivAt (P.v ∘ u) ((-P.k / ‖P.x (u t)‖^3) • P.x (u t) + P.F (u t)) t := by
  have e := preserve o h z.valid
  have b := z.positive o.self_of_nhds e
  obtain ⟨u,j⟩ := inverse (d := fun s => (P.r s)⁻¹) (w.mono fun _ hs => hs.continuousAt)
    ((b.and (w.filter_mono nhdsWithin_le_nhds)).mono fun _ hs =>
      ⟨inv_pos.mpr hs.1,by simpa only [inv_inv] using hs.2⟩)
  have us := j.left.self_of_nhds
  have good := j.thin.eventually (b.and ((e.and o).filter_mono nhdsWithin_le_nhds))
  refine ⟨u,j,?_,?_,?_,?_⟩
  · apply ContinuousAt.comp _ j.cont
    rw [us]
    exact o.self_of_nhds.dx.continuousAt
  · simp [us,x,z.p,z.r]
  · refine ((z.direction o.self_of_nhds e).comp j.thin).congr' ?_
    filter_upwards [good] with t ht
    simp only [Function.comp_apply,length ht.2.1 ht.1]
  filter_upwards [good,j.rate] with t ht hd
  exact ⟨ht.1.trans_eq (length ht.2.1 ht.1).symm,energy ht.2.1 ht.1,ht.2.2.newton ht.2.1 ht.1 hd⟩

end Start

end Clock.Pair
end
end
