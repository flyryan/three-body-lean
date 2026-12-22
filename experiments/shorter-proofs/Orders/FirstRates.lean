module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-!
# Labelled distances. The least derivative order on each ordinary initial triangle

Fix positive masses and gravity. Prescribe the initial positions of a spatial
Newtonian triple and the instantaneous rates of change of the three distances.
How many derivatives of the distances force the entire distance history?

* Two for a collinear start.
* Three for a noncollinear triangle with unequal sides.
* Four for an equilateral triangle with unequal rates.
* Five for an equilateral triangle with equal rates.

Here "unequal" means "not all equal". Both solutions are ordinary on open
intervals containing zero. The conclusion concerns their common interval.

The proof singles out one undetermined entry of a Gram matrix. If the entry
differs in the two motions, each further equality of distance derivatives
forces one more equality between the sides of the first triangle. A rotation
about a tilted axis realizes both signs, for every prescribed set of rates.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Distances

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

/-- Newtonian acceleration of each labeled body. In the applications below
the three pair distances are positive everywhere on the open time interval. -/
def accel (Q : Bodies E) : Bodies E :=
  (M.G • (M.m₂ • pull (Q.2.1-Q.1) + M.m₃ • pull (Q.2.2-Q.1)),
   M.G • (M.m₃ • pull (Q.2.2-Q.2.1) - M.m₁ • pull (Q.2.1-Q.1)),
   M.G • (-(M.m₁ • pull (Q.2.2-Q.1)) - M.m₂ • pull (Q.2.2-Q.2.1)))

end Masses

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

namespace Release

variable {Q : Bodies E}

lemma pull_smooth {g : Bodies E → E} (hg : ContDiffAt ℝ 1 g Q) (hn : 0 < ‖g Q‖) :
    ContDiffAt ℝ 1 (fun q => pull (g q)) Q := by
  have h := ((hg.norm ℝ (norm_pos_iff.mp hn)).pow 3).inv (pow_ne_zero 3 hn.ne')
  exact h.smul hg

theorem accel_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 M.accel Q := by
  unfold Sundman.ordinary Gaps.regular at h
  rw [gap_sum] at h
  have a := pull_smooth (g := fun q : Bodies E => q.2.1-q.1) (Q := Q) (by fun_prop) h.1
  have b := pull_smooth (g := fun q : Bodies E => q.2.2-q.2.1) (Q := Q) (by fun_prop) h.2.1
  have c := pull_smooth (g := fun q : Bodies E => q.2.2-q.1) (Q := Q) (by fun_prop) h.2.2
  unfold Masses.accel
  fun_prop

end Release

end Distances

namespace Distances

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma dot3 (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp
  ring

lemma norm3 (x : E) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [← real_inner_self_eq_norm_sq,dot3]
  ring

abbrev Triple3 := Bodies E

lemma ordinary_edges (q : Triple3) : Sundman.ordinary q ↔
    q.2.1 - q.1 ≠ 0 ∧ q.2.2 - q.2.1 ≠ 0 ∧ q.1 - q.2.2 ≠ 0 := by
  have he : leftGap q + rightGap q = -(q.1-q.2.2) := by unfold leftGap rightGap; abel
  rw [Sundman.ordinary,Gaps.regular,he,norm_neg]
  simp only [norm_pos_iff,leftGap,rightGap]

/-- An ordinary classical solution on an open interval containing zero. -/
structure Arc (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  isOpen : IsOpen D
  interval : IsPreconnected D
  origin : 0 ∈ D
  position : f 0 = P
  velocity : HasDerivAt f V 0
  ordinary : ∀ t ∈ D, Sundman.ordinary (f t)
  laws : ∀ t ∈ D, DifferentiableAt ℝ f t ∧ HasDerivAt (deriv f) (M.accel (f t)) t

theorem Arc.start (M : Masses) (P V : Triple3) (hp : Sundman.ordinary P) :
    ∃ D f, Arc M P V D f := by
  let X (z : Triple3 × Triple3) := (z.2,M.accel z.1)
  have hx : ContDiffAt ℝ 1 X (P,V) :=
    contDiffAt_snd.prodMk ((Release.accel_regular M hp).comp (P,V) contDiffAt_fst)
  obtain ⟨u,hu,r,hr,h⟩ :=
    hx.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let q (t : ℝ) := (u t).1
  have hq : q 0 = P := congrArg Prod.fst hu
  have dq : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt q (u t).2 t := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self 0 hr) (lt_add_of_pos_right 0 hr)] with t ht
    exact (ContinuousLinearMap.fst ℝ Triple3 Triple3).hasFDerivAt.comp_hasDerivAt t (h t ht)
  have od := Sundman.ordinary_near dq.self_of_nhds.continuousAt (by rw [hq]; exact hp)
  have eq : deriv q =ᶠ[𝓝 (0:ℝ)] fun t => (u t).2 := dq.mono fun _ h => h.deriv
  have law : ∀ᶠ t in 𝓝 (0:ℝ), Sundman.ordinary (q t) ∧ DifferentiableAt ℝ q t ∧
      HasDerivAt (deriv q) (M.accel (q t)) t := by
    filter_upwards [od,dq,eventually_eventually_nhds.mpr eq,
      Ioo_mem_nhds (sub_lt_self 0 hr) (lt_add_of_pos_right 0 hr)] with t ht d e hq'
    exact ⟨ht,d.differentiableAt,HasDerivAt.congr_of_eventuallyEq
      ((ContinuousLinearMap.snd ℝ Triple3 Triple3).hasFDerivAt.comp_hasDerivAt t (h t hq')) e⟩
  obtain ⟨a,b,hab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp law
  have hv := dq.self_of_nhds
  rw [hu] at hv
  exact ⟨Ioo a b,q,isOpen_Ioo,isPreconnected_Ioo,hab,hq,hv,
    fun _ ht => (sub ht).1,fun _ ht => (sub ht).2⟩

end Distances

end
end

/-! # Finite comparisons of derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Distances.Sides

abbrev Trace := ℝ → ℝ

variable {a b c d : Trace} {m n : ℕ}

def Regular (n : ℕ) (a : Trace) : Prop :=
  ∀ k < n, ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (iteratedDeriv k a) t

/-- Equality of derivatives in physical time up to and including n.
The regularity fields justify every use of the derivative. -/
structure Same (n : ℕ) (a b : Trace) : Prop where
  left : Regular n a
  right : Regular n b
  jets : ∀ k ≤ n, iteratedDeriv k a 0 = iteratedDeriv k b 0

lemma Regular.lower (h : Regular n a) (hm : m ≤ n) : Regular m a :=
  fun i hi => h i (hi.trans_le hm)

lemma Regular.diff (h : Regular (n+1) a) : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t := by
  simpa using h 0 (Nat.zero_lt_succ _)

lemma Regular.shift (h : Regular (n+1) a) : Regular n (deriv a) := by
  intro k hk
  simpa only [iteratedDeriv_succ'] using h (k+1) (Nat.succ_lt_succ hk)

lemma Regular.up (h : Regular n (deriv a))
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t) : Regular (n+1) a := by
  intro k hk
  cases k with
  | zero => simpa using hd
  | succ k => rw [iteratedDeriv_succ']; exact h k (Nat.lt_of_succ_lt_succ hk)

theorem Same.lower (h : Same n a b) (hm : m ≤ n) : Same m a b :=
  ⟨h.left.lower hm,h.right.lower hm,fun i hi => h.jets i (hi.trans hm)⟩

lemma Same.value (h : Same n a b) : a 0 = b 0 := by simpa using h.jets 0 (Nat.zero_le _)

lemma Same.drop (h : Same (n+1) a b) : Same n a b := h.lower (Nat.le_succ _)

lemma Same.shift (h : Same (n+1) a b) : Same n (deriv a) (deriv b) := by
  refine ⟨h.left.shift,h.right.shift,fun k hk => ?_⟩
  simpa only [iteratedDeriv_succ'] using h.jets (k+1) (Nat.succ_le_succ hk)

lemma Same.up (h : Same n (deriv a) (deriv b)) (he : a 0 = b 0)
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ b t) : Same (n+1) a b := by
  refine ⟨h.left.up ha,h.right.up hb,?_⟩
  intro k hk
  cases k with
  | zero => simpa using he
  | succ k => simpa only [iteratedDeriv_succ'] using h.jets k (Nat.le_of_succ_le_succ hk)

lemma Same.zero (h : a 0 = b 0) : Same 0 a b := by
  refine ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ hi => (Nat.not_lt_zero _ hi).elim,?_⟩
  intro k hk
  simpa [Nat.eq_zero_of_le_zero hk] using h

lemma Regular.congr (h : Regular n a) (he : a =ᶠ[𝓝 0] b) : Regular n b := by
  intro i hi
  filter_upwards [h i hi, eventually_eventually_nhds.mpr (he.iteratedDeriv i)] with t ht ht'
  exact ht.congr_of_eventuallyEq (EventuallyEq.symm ht')

lemma Regular.same (h : Regular n a) : Same n a a :=
  ⟨h,h,fun _ _ => rfl⟩

lemma Same.symm (h : Same n a b) : Same n b a :=
  ⟨h.right,h.left,fun i hi => (h.jets i hi).symm⟩

lemma Same.trans (h : Same n a b) (k : Same n b c) : Same n a c :=
  ⟨h.left,k.right,fun i hi => (h.jets i hi).trans (k.jets i hi)⟩

theorem Same.congr (h : Same n a b) (ha : a =ᶠ[𝓝 0] c) (hb : b =ᶠ[𝓝 0] d) :
    Same n c d :=
  ⟨h.left.congr ha,h.right.congr hb,fun i hi =>
    (ha.iteratedDeriv_eq i).symm.trans ((h.jets i hi).trans (hb.iteratedDeriv_eq i))⟩

lemma Same.const (n : ℕ) (k : ℝ) : Same n (fun _ => k) (fun _ => k) := by
  induction n generalizing k with
  | zero => exact Same.zero rfl
  | succ n ih =>
    have hh : deriv (fun _ : ℝ => k) = fun _ => 0 :=
      funext (fun x => (hasDerivAt_const x k).deriv)
    apply Same.up _ rfl (Eventually.of_forall fun _ => differentiableAt_const _)
      (Eventually.of_forall fun _ => differentiableAt_const _)
    rw [hh]
    exact ih 0

def Rate (a b : Trace) : Prop := ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt a (b t) t

lemma Rate.eq (h : Rate a b) : deriv a =ᶠ[𝓝 0] b :=
  h.mono (fun _ ht => ht.deriv)

lemma Rate.diff (h : Rate a b) : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t :=
  h.mono (fun _ ht => ht.differentiableAt)

lemma Same.next (h : Same (n+1) a b) (ha : Rate a c) (hb : Rate b d) : Same n c d :=
  h.shift.congr ha.eq hb.eq

lemma Same.rise (h : Same n c d) (h₀ : a 0 = b 0) (ha : Rate a c) (hb : Rate b d) :
    Same (n+1) a b := (h.congr ha.eq.symm hb.eq.symm).up h₀ ha.diff hb.diff

lemma Same.add (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t + c t) (fun t => b t + d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value,k.value])
  | succ n ih =>
    have hs := ih h.shift k.shift
    refine hs.rise (by rw [h.value,k.value]) ?_ ?_
    · filter_upwards [h.left.diff,k.left.diff] with t ha hc
      exact ha.hasDerivAt.add hc.hasDerivAt
    filter_upwards [h.right.diff,k.right.diff] with t hb hd
    exact hb.hasDerivAt.add hd.hasDerivAt

lemma Same.sub (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t - c t) (fun t => b t - d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value,k.value])
  | succ n ih =>
    have hs := ih h.shift k.shift
    refine hs.rise (by rw [h.value,k.value]) ?_ ?_
    · filter_upwards [h.left.diff,k.left.diff] with t ha hc
      exact ha.hasDerivAt.sub hc.hasDerivAt
    filter_upwards [h.right.diff,k.right.diff] with t hb hd
    exact hb.hasDerivAt.sub hd.hasDerivAt

lemma Same.mul (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t * c t) (fun t => b t * d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value,k.value])
  | succ n ih =>
    have hs := (ih h.shift k.drop).add (ih h.drop k.shift)
    refine hs.rise (by rw [h.value,k.value]) ?_ ?_
    · filter_upwards [h.left.diff,k.left.diff] with t ha hc
      exact ha.hasDerivAt.mul hc.hasDerivAt
    filter_upwards [h.right.diff,k.right.diff] with t hb hd
    exact hb.hasDerivAt.mul hd.hasDerivAt

lemma Same.scale (r : ℝ) (h : Same n a b) : Same n (fun t => r*a t) (fun t => r*b t) :=
  (Same.const _ _).mul h

lemma Same.sq (h : Same n a b) : Same n (fun t => a t ^ 2) (fun t => b t ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma Same.cube (h : Same n a b) : Same n (fun t => a t ^ 3) (fun t => b t ^ 3) := by
  simpa only [pow_succ] using h.sq.mul h

lemma Regular.ne (h : Regular (n+1) a) (ha : a 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), a t ≠ 0 := h.diff.self_of_nhds.continuousAt.eventually_ne ha

lemma Regular.inv_rate (h : Regular (n+1) a) (ha : a 0 ≠ 0) :
    Rate (fun t => (a t)⁻¹) (fun t => (-1)*deriv a t*((a t)⁻¹)^2) := by
  filter_upwards [h.diff,h.ne ha] with t ht hp
  rw [inv_pow,neg_one_mul,←div_eq_mul_inv]
  exact ht.hasDerivAt.inv hp

lemma Same.inv (h : Same n a b) (ha : a 0 ≠ 0) :
    Same n (fun t => (a t)⁻¹) (fun t => (b t)⁻¹) := by
  induction n generalizing a b with
  | zero => exact Same.zero (by rw [h.value])
  | succ n ih =>
    have hb : b 0 ≠ 0 := h.value ▸ ha
    exact ((h.shift.scale (-1)).mul (ih h.drop ha).sq).rise
      (by rw [h.value]) (h.left.inv_rate ha) (h.right.inv_rate hb)

lemma Regular.sqrt_rate (h : Regular (n+1) a) (ha : a 0 ≠ 0) :
    Rate (fun t => Real.sqrt (a t)) (fun t => deriv a t*(2*Real.sqrt (a t))⁻¹) := by
  filter_upwards [h.diff,h.ne ha] with t ht hp
  simpa only [div_eq_mul_inv] using ht.hasDerivAt.sqrt hp

lemma Same.root (h : Same n a b) (ha : 0 < a 0) :
    Same n (fun t => Real.sqrt (a t)) (fun t => Real.sqrt (b t)) := by
  induction n generalizing a b with
  | zero => exact Same.zero (by rw [h.value])
  | succ n ih =>
    have hb : 0 < b 0 := h.value ▸ ha
    have hh := ((ih h.drop ha).scale 2).inv (by positivity)
    exact (h.shift.mul hh).rise (by rw [h.value])
      (h.left.sqrt_rate ha.ne') (h.right.sqrt_rate hb.ne')

def factor (a : Trace) (t : ℝ) := (Real.sqrt (a t))⁻¹ ^ 3

lemma Same.gravity (h : Same n a b) (ha : 0 < a 0) : Same n (factor a) (factor b) :=
  ((h.root ha).inv (Real.sqrt_pos.mpr ha).ne').cube

lemma extract (hb : Regular n b)
    (h : Same n (fun t => a t - b t) (fun _ => 0)) : Same n a b := by
  apply (h.add hb.same).congr <;> filter_upwards with t <;> ring

lemma cancel (h : Same n (fun t => a t*b t) (fun _ => 0)) (hb : Regular (n+1) b)
    (hp : b 0 ≠ 0) : Same n a (fun _ => 0) := by
  apply (h.mul ((hb.same.drop).inv hp)).congr
  · filter_upwards [hb.ne hp] with t ht
    exact mul_inv_cancel_right₀ ht _
  filter_upwards with t
  simp

lemma eliminate (h : Same n (fun t => a t*c t) (fun t => b t*d t))
    (hab : Same n a b) (hc : Regular (n+1) c) (hd : Regular (n+1) d)
    (hne : c 0 ≠ d 0) : Same n a (fun _ => 0) := by
  refine cancel (b:=fun t => c t-d t) ?_ (hc.same.sub hd.same).left (sub_ne_zero.mpr hne)
  apply (h.sub (hab.mul hd.same.drop)).congr <;> filter_upwards with t <;> ring

lemma remove_cube (ha : Regular (n+1) a) (hb : Regular (n+1) b)
    (pa : 0 < a 0) (pb : 0 < b 0)
    (h : Same n (fun t => a t^3) (fun t => b t^3)) : Same n a b := by
  have hf := ((ha.same.sq.add (ha.same.mul hb.same)).add hb.same.sq).left
  apply extract hb.same.drop.left
  refine cancel ?_ hf (by positivity)
  apply (h.sub h.right.same).congr <;> filter_upwards with t <;> ring

lemma remove_factor (ha : Regular (n+1) a) (hb : Regular (n+1) b)
    (pa : 0 < a 0) (pb : 0 < b 0)
    (h : Same n (factor a) (factor b)) : Same n a b := by
  have hs := h.sq.inv (by unfold factor; positivity)
  have hc (x : ℝ) (hx : 0 < x) : (((Real.sqrt x)⁻¹^3)^2)⁻¹ = x^3 := by
    rw [inv_pow,inv_pow,inv_inv,←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hx.le]
  apply remove_cube ha hb pa pb
  apply hs.congr
  · filter_upwards [ha.diff.self_of_nhds.continuousAt.eventually (lt_mem_nhds pa)] with t ht
    exact hc _ ht
  filter_upwards [hb.diff.self_of_nhds.continuousAt.eventually (lt_mem_nhds pb)] with t ht
  exact hc _ ht

end Distances.Sides

end
end

/-! # The scalar equations and the first nonzero side difference -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Distances.Sides

/-- For one directed edge U these are U·U, U·U' and U'·U'. -/
structure Row where
  s : Trace
  h : Trace
  v : Trace

/-- The three edges are B−A, C−B, A−C, in that order.
The signed entry is U·V'−U'·V for any two consecutive edges. -/
structure Shape where
  a : Row
  b : Row
  c : Row
  d : Trace

/-- U·V and its derivative, for consecutive edges U,V,W with sum zero. -/
def mid (x y z : Row) (t : ℝ) := (1/2:ℝ)*(z.s t-x.s t-y.s t)

def changeMid (x y z : Row) (t : ℝ) := z.h t-x.h t-y.h t

/-- T is G times the total mass. i is G times the mass opposite edge U.
Then U'' = along U + across V, where the two coefficients are scalar. -/
def along (T i : ℝ) (x z : Row) (t : ℝ) :=
  (-T)*factor x.s t + i*(factor x.s t-factor z.s t)

def across (i : ℝ) (y z : Row) (t : ℝ) :=
  i*(factor y.s t-factor z.s t)

def force (T i : ℝ) (x y z : Row) (t : ℝ) :=
  along T i x z t*x.s t + across i y z t*mid x y z t

def work (T i : ℝ) (x y z : Row) (t : ℝ) :=
  2*along T i x z t*x.h t + across i y z t*changeMid x y z t

def twist (T i j : ℝ) (x y z : Row) (t : ℝ) :=
  (along T j y x t - along T i x z t)*mid x y z t +
    across j z x t * mid z x y t - across i y z t*y.s t

structure Law (T i : ℝ) (d : Trace) (x y z : Row) : Prop where
  mass : 0 < i
  pos : 0 < x.s 0
  size : Rate x.s (fun t => 2*x.h t)
  slope : Rate x.h (fun t => x.v t+force T i x y z t)
  speed : Rate x.v (fun t => work T i x y z t-across i y z t*d t)

structure Dynamics (T i j k : ℝ) (p : Shape) : Prop where
  first : Law T i p.d p.a p.b p.c
  second : Law T j p.d p.b p.c p.a
  third : Law T k p.d p.c p.a p.b
  last : Rate p.d (twist T i j p.a p.b p.c)

structure Close (n : ℕ) (x y : Row) : Prop where
  s : Same n x.s y.s
  h : Same n x.h y.h
  v : Same n x.v y.v

structure Three (n : ℕ) (p q : Shape) : Prop where
  a : Same n p.a.s q.a.s
  b : Same n p.b.s q.b.s
  c : Same n p.c.s q.c.s

structure Rows (n : ℕ) (p q : Shape) : Prop where
  a : Close n p.a q.a
  b : Close n p.b q.b
  c : Close n p.c q.c

variable {x y z u v w : Row} {p q : Shape} {d l : Trace}
  {T i j k r : ℝ} {m n : ℕ}

lemma Close.symm (h : Close n x y) : Close n y x :=
  ⟨h.s.symm,h.h.symm,h.v.symm⟩

lemma Close.trans (h : Close n x y) (k : Close n y z) : Close n x z :=
  ⟨h.s.trans k.s,h.h.trans k.h,h.v.trans k.v⟩

lemma Rows.sizes (h : Rows n p q) : Three n p q := ⟨h.a.s,h.b.s,h.c.s⟩

lemma Three.lower (h : Three n p q) (hm : m ≤ n) : Three m p q :=
  ⟨h.a.lower hm,h.b.lower hm,h.c.lower hm⟩

lemma middle (hx : Same n x.s u.s) (hy : Same n y.s v.s) (hz : Same n z.s w.s) :
    Same n (mid x y z) (mid u v w) :=
  ((hz.sub hx).sub hy).scale _

lemma almost (hx : Close n x u) (hy : Close n y v) (hz : Close n z w) :
    Same n (changeMid x y z) (changeMid u v w) :=
  (hz.h.sub hx.h).sub hy.h

lemma main_coeff (T i : ℝ) (hx : Same n x.s u.s) (hz : Same n z.s w.s)
    (px : 0 < x.s 0) (pz : 0 < z.s 0) :
    Same n (along T i x z) (along T i u w) :=
  ((hx.gravity px).scale _).add (((hx.gravity px).sub (hz.gravity pz)).scale _)

lemma cross_coeff (i : ℝ) (hy : Same n y.s v.s) (hz : Same n z.s w.s)
    (py : 0 < y.s 0) (pz : 0 < z.s 0) :
    Same n (across i y z) (across i v w) :=
  ((hy.gravity py).sub (hz.gravity pz)).scale _

lemma forces (hx : Same n x.s u.s) (hy : Same n y.s v.s) (hz : Same n z.s w.s)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w)) :
    Same n (force T i x y z) (force T r u v w) :=
  (ha.mul hx).add (hb.mul (middle hx hy hz))

lemma powers (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w)) :
    Same n (work T i x y z) (work T r u v w) :=
  ((ha.scale 2).mul hx.h).add (hb.mul (almost hx hy hz))

lemma advance (H : Law T i d x y z) (K : Law T r l u v w)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w))
    (hd : Same n (fun t => across i y z t*d t) (fun t => across r v w t*l t)) :
    Close (n+1) x u :=
  ⟨(hx.h.scale 2).rise hx.s.value H.size K.size,
    (hx.v.add (forces hx.s hy.s hz.s ha hb)).rise hx.h.value H.slope K.slope,
    ((powers hx hy hz ha hb).sub hd).rise hx.v.value H.speed K.speed⟩

lemma step (H : Law T i d x y z) (K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (hd : Same n d l) : Close (n+1) x u :=
  advance H K hx hy hz (main_coeff T i hx.s hz.s H.pos pz)
    (cross_coeff i hy.s hz.s py pz) ((cross_coeff i hy.s hz.s py pz).mul hd)

lemma signed_rate (P : Dynamics T i j k p) (h : Three n p q) :
    Same n (twist T i j p.a p.b p.c) (twist T i j q.a q.b q.c) := by
  have a := P.first.pos
  have b := P.second.pos
  have c := P.third.pos
  exact ((((main_coeff T j h.b h.a b a).sub (main_coeff T i h.a h.c a c)).mul
    (middle h.a h.b h.c)).add
    ((cross_coeff j h.c h.a c a).mul (middle h.c h.a h.b))).sub
    ((cross_coeff i h.b h.c b c).mul h.b)

theorem aligned (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (hd : p.d 0 = q.d 0) (n : ℕ) : Rows n p q ∧ Same n p.d q.d := by
  induction n with
  | zero => exact ⟨h,Same.zero hd⟩
  | succ n ih =>
    obtain ⟨hh,hk⟩ := ih
    exact ⟨⟨step P.first Q.first P.second.pos P.third.pos hh.a hh.b hh.c hk,
      step P.second Q.second P.third.pos P.first.pos hh.b hh.c hh.a hk,
      step P.third Q.third P.first.pos P.second.pos hh.c hh.a hh.b hk⟩,
      (signed_rate P hh.sizes).rise hd P.last Q.last⟩

/-! ## Equal rows -/

lemma Close.self (x : Row) : Close 0 x x :=
  ⟨Same.zero rfl,Same.zero rfl,Same.zero rfl⟩

theorem Dynamics.regular (P : Dynamics T i j k p) (n : ℕ) :
    Rows n p p ∧ Same n p.d p.d :=
  aligned P P ⟨.self _,.self _,.self _⟩ rfl n

lemma zero_cross (i : ℝ) (h : Same n y.s z.s) (py : 0 < y.s 0) :
    Same n (across i y z) (fun _ => 0) := by
  have hh := h.gravity py
  apply ((hh.sub hh.right.same).scale i).congr EventuallyEq.rfl
  filter_upwards with t
  ring

lemma only_main (T i : ℝ) (h : Same n x.s z.s) (px : 0 < x.s 0) :
    Same n (along T i x z) (fun t => (-T)*factor x.s t) := by
  have hh := h.gravity px
  apply ((hh.left.same.scale (-T)).add (zero_cross i h px)).congr EventuallyEq.rfl
  filter_upwards with t
  ring

lemma no_twist {a : Trace} (h : Same n a (fun _ => 0)) (hd : Regular n d) :
    Same n (fun t => a t*d t) (fun _ => 0) := by
  apply (h.mul hd.same).congr EventuallyEq.rfl
  filter_upwards with t
  ring

/-- No common opposite mass or signed motion is required here. -/
lemma equal_step (H : Law T i d x y z) (K : Law T r l u v w)
    (py : 0 < y.s 0) (pv : 0 < v.s 0)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (hxy : Same n x.s y.s) (hyz : Same n y.s z.s)
    (hd : Regular n d) (hl : Regular n l) : Close (n+1) x u := by
  have ha := only_main T i (hxy.trans hyz) H.pos
  have hb := only_main T r (hx.s.symm.trans ((hxy.trans hyz).trans hz.s)) K.pos
  have h₁ := zero_cross i hyz py
  have h₂ := zero_cross r (hy.s.symm.trans (hyz.trans hz.s)) pv
  exact advance H K hx hy hz
    (ha.trans (((hx.s.gravity H.pos).scale (-T)).trans hb.symm))
    (h₁.trans h₂.symm) ((no_twist h₁ hd).trans (no_twist h₂ hl).symm)

structure EqualLengths (n : ℕ) (p : Shape) : Prop where
  ab : Same n p.a.s p.b.s
  bc : Same n p.b.s p.c.s

lemma EqualLengths.ca (h : EqualLengths n p) : Same n p.c.s p.a.s :=
  (h.ab.trans h.bc).symm

lemma EqualLengths.lower (h : EqualLengths n p) (hm : m ≤ n) : EqualLengths m p :=
  ⟨h.ab.lower hm,h.bc.lower hm⟩

theorem rows_step (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows n p q) (hv : EqualLengths n p) : Rows (n+1) p q := by
  have hd := (P.regular n).2.left
  have hl := (Q.regular n).2.left
  exact ⟨equal_step P.first Q.first P.second.pos Q.second.pos h.a h.b h.c hv.ab hv.bc hd hl,
    equal_step P.second Q.second P.third.pos Q.third.pos h.b h.c h.a hv.bc hv.ca hd hl,
    equal_step P.third Q.third P.first.pos Q.first.pos h.c h.a h.b hv.ca hv.ab hd hl⟩

theorem round (P : Dynamics T i j k p) (hab : Close 0 p.a p.b) (hbc : Close 0 p.b p.c)
    (n : ℕ) : Close n p.a p.b ∧ Close n p.b p.c := by
  induction n with
  | zero => exact ⟨hab,hbc⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih
    have hc := (ha.trans hb).symm
    have hd := (P.regular n).2.left
    exact ⟨equal_step P.first P.second P.second.pos P.third.pos ha hb hc ha.s hb.s hd hd,
      equal_step P.second P.third P.third.pos P.first.pos hb hc ha hb.s hc.s hd hd⟩

/-! ## Detecting the remaining angular datum -/

lemma recover_h (H : Law T i d x y z) (K : Law T r l u v w)
    (h : Same (n+1) x.s u.s) : Same n x.h u.h := by
  apply ((h.next H.size K.size).scale (1/2)).congr <;> filter_upwards with t <;> ring

lemma recover_row (H : Law T i d x y z) (K : Law T r l u v w)
    (h : Same (n+2) x.s u.s)
    (hf : Same n (force T i x y z) (force T r u v w)) : Close n x u := by
  have hh := recover_h H K h
  refine ⟨h.drop.drop,hh.drop,?_⟩
  apply ((hh.next H.slope K.slope).sub hf).congr <;> filter_upwards with t <;> ring

lemma columns (H : Law T i d x y z) (_K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0) (hx : Same n x.s u.s)
    (hy : Same n y.s v.s) (hz : Same n z.s w.s) :
    Same n (force T i x y z) (force T i u v w) :=
  forces hx hy hz (main_coeff T i hx hz H.pos pz) (cross_coeff i hy hz py pz)

theorem recover (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Three (n+2) p q) : Rows n p q := by
  have a := P.first.pos
  have b := P.second.pos
  have c := P.third.pos
  have o := h.lower (show n ≤ n+2 by omega)
  exact ⟨recover_row P.first Q.first h.a (columns P.first Q.first b c o.a o.b o.c),
    recover_row P.second Q.second h.b (columns P.second Q.second c a o.b o.c o.a),
    recover_row P.third Q.third h.c (columns P.third Q.third a b o.c o.a o.b)⟩

lemma extend_row (H : Law T i d x y z) (K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w) : Same (n+2) x.s u.s := by
  have hf := columns H K py pz hx.s hy.s hz.s
  have hh := (hx.v.add hf).rise hx.h.value H.slope K.slope
  exact (hh.scale 2).rise hx.s.value H.size K.size

theorem extend (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows n p q) : Three (n+2) p q :=
  ⟨extend_row P.first Q.first P.second.pos P.third.pos h.a h.b h.c,
    extend_row P.second Q.second P.third.pos P.first.pos h.b h.c h.a,
    extend_row P.third Q.third P.first.pos P.second.pos h.c h.a h.b⟩

lemma reveal (H : Law T i d x y z) (K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0)
    (hx : Close (n+1) x u) (hy : Close (n+1) y v) (hz : Close (n+1) z w)
    (hd : Regular (n+1) d) (hl : Regular (n+1) l) (hne : d 0 ≠ l 0) :
    Same n y.s z.s := by
  have hh := hx.v.next H.speed K.speed
  have ha := main_coeff T i hx.s hz.s H.pos pz
  have hb := cross_coeff i hy.s hz.s py pz
  have hw := powers hx hy hz ha hb
  have hc : Same n (fun t => across i y z t*d t) (fun t => across i v w t*l t) := by
    apply (hw.drop.sub hh).congr <;> filter_upwards with t <;> ring
  have he := eliminate hc hb.drop hd hl hne
  have hi := H.mass.ne'
  apply remove_factor hy.s.left hz.s.left py pz
  apply extract (hz.s.drop.gravity pz).left
  apply (he.scale i⁻¹).congr
  · filter_upwards with t
    exact inv_mul_cancel_left₀ hi _
  filter_upwards with t
  ring

theorem hidden (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Three (n+3) p q) (hne : p.d 0 ≠ q.d 0) : EqualLengths n p := by
  have hv : Rows (n+1) p q := recover P Q h
  have hd := (P.regular (n+1)).2.left
  have hl := (Q.regular (n+1)).2.left
  exact ⟨reveal P.third Q.third P.first.pos P.second.pos hv.c hv.a hv.b hd hl hne,
    reveal P.first Q.first P.second.pos P.third.pos hv.a hv.b hv.c hd hl hne⟩

lemma equal_pair (H : Law T i d x y z) (K : Law T j d y z x) (pz : 0 < z.s 0)
    (ha : Same 2 x.s y.s) (hb : Same 2 y.s z.s) (hc : Same 2 z.s x.s) : Close 0 x y := by
  have hs := (only_main T i hc.symm H.pos).trans
    (((ha.gravity H.pos).scale (-T)).trans (only_main T j ha.symm K.pos).symm)
  have ht := (zero_cross i hb K.pos).trans (zero_cross j hc pz).symm
  exact recover_row H K ha (forces ha hb hc hs ht).drop.drop

end Distances.Sides

namespace Distances.Sides

variable {T i j k : ℝ} {n : ℕ} {p q : Shape}

theorem second (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    Three 2 p q ↔ Rows 0 p q :=
  ⟨fun h => recover P Q h, fun h => extend P Q h⟩

lemma hold (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (he : EqualLengths n p) : Rows (n+1) p q := by
  induction n with
  | zero => exact rows_step P Q h he
  | succ n ih => exact rows_step P Q (ih (he.lower (Nat.le_succ _))) he

/-- If the signed terms differ, the lengths in each motion must agree with one
another through order n for the motions to match through order n+3. -/
theorem compare_orders (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    Three (n+3) p q ↔ Rows 0 p q ∧ (p.d 0 = q.d 0 ∨ EqualLengths n p) := by
  constructor
  · intro h
    exact ⟨(second P Q).mp (h.lower (by omega)), or_iff_not_imp_left.mpr (hidden P Q h)⟩
  rintro ⟨h,hd|he⟩
  · exact (aligned P Q h hd _).1.sizes
  exact extend P Q (hold P Q h he)

def EqualRows (p : Shape) : Prop := Close 0 p.a p.b ∧ Close 0 p.b p.c

theorem second_inside (P : Dynamics T i j k p) :
    EqualLengths 2 p ↔ EqualRows p := by
  constructor
  · intro hh
    exact ⟨equal_pair P.first P.second P.third.pos hh.ab hh.bc hh.ca,
      equal_pair P.second P.third P.first.pos hh.bc hh.ca hh.ab⟩
  rintro ⟨ha,hb⟩
  have hh := round P ha hb 2
  exact ⟨hh.1.s,hh.2.s⟩

theorem compare_all (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    Three 5 p q ↔ Rows 0 p q ∧ (p.d 0 = q.d 0 ∨ EqualRows p) := by
  rw [compare_orders (n := 2) P Q, second_inside P]

end Distances.Sides

end
end

/-! # The measured derivatives in Newtonian motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Distances.Signal

open Distances.Release
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

lemma by_body {w : Triple3} (h : HasDerivAt f w t) :
    HasDerivAt (fun u => (f u).1) w.1 t ∧
    HasDerivAt (fun u => (f u).2.1) w.2.1 t ∧
    HasDerivAt (fun u => (f u).2.2) w.2.2 t := by
  have hh := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hh,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hh⟩

end Distances.Signal

namespace Distances.Sides

open Distances.Release

def distances (P : Triple3) := (‖P.2.1-P.1‖,‖P.2.2-P.2.1‖,‖P.1-P.2.2‖)

structure Edge where
  q : ℝ → E
  u : ℝ → E

def Edge.row (x : Edge) : Row :=
  ⟨fun t => ‖x.q t‖^2,fun t => ⟪x.q t,x.u t⟫,fun t => ‖x.u t‖^2⟩

def Edge.skew (x y : Edge) (t : ℝ) :=
  ⟪x.q t,y.u t⟫ - ⟪x.u t,y.q t⟫

structure Cycle (x y z : Edge) : Prop where
  sides : ∀ t, z.q t = -(x.q t+y.q t)
  speeds : ∀ t, z.u t = -(x.u t+y.u t)

variable {X Y Z : Edge}

lemma Cycle.rotate (h : Cycle X Y Z) : Cycle Y Z X := by
  constructor
  · intro t
    rw [h.sides]
    abel
  intro t
  rw [h.speeds]
  abel

lemma Cycle.skew (h : Cycle X Y Z) : X.skew Y = Y.skew Z := by
  funext t
  simp only [Edge.skew,h.sides,h.speeds,inner_neg_right,inner_add_right]
  rw [real_inner_comm (Y.q t) (X.u t),real_inner_comm (Y.u t) (X.q t),
    real_inner_comm (Y.q t) (Y.u t)]
  ring

lemma Cycle.inner (h : Cycle X Y Z) (t : ℝ) :
    mid X.row Y.row Z.row t = ⟪X.q t,Y.q t⟫ := by
  simp only [mid,Edge.row,h.sides,norm_neg,norm_add_sq_real]
  ring

lemma Cycle.speed (h : Cycle X Y Z) (t : ℝ) :
    changeMid X.row Y.row Z.row t - X.skew Y t = 2*⟪X.u t,Y.q t⟫ := by
  simp only [changeMid,Edge.row,Edge.skew,h.sides,h.speeds,inner_neg_right,
    inner_neg_left,inner_add_right,inner_add_left]
  rw [real_inner_comm (Y.q t) (X.u t)]
  ring

variable {t T i j k : ℝ}

def vec (T i : ℝ) (X Y Z : Edge) (t : ℝ) :=
  along T i X.row Z.row t • X.q t + across i Y.row Z.row t • Y.q t

lemma Cycle.force_proj (h : Cycle X Y Z) (T i t : ℝ) :
    ⟪X.q t,vec T i X Y Z t⟫ = force T i X.row Y.row Z.row t := by
  rw [vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,force,h.inner]
  rfl

lemma Cycle.work_proj (h : Cycle X Y Z) (T i t : ℝ) :
    2*⟪X.u t,vec T i X Y Z t⟫ =
      work T i X.row Y.row Z.row t - across i Y.row Z.row t*X.skew Y t := by
  rw [vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (X.q t) (X.u t),work]
  rw [sub_eq_iff_eq_add.mp (h.speed t)]
  change 2*(_+_) = 2*_ *⟪X.q t,X.u t⟫ + _ - _
  ring

lemma Cycle.twist_proj (h : Cycle X Y Z) (T i j t : ℝ) :
    ⟪X.q t,vec T j Y Z X t⟫ - ⟪vec T i X Y Z t,Y.q t⟫ =
      twist T i j X.row Y.row Z.row t := by
  simp only [vec,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,twist,h.inner,h.rotate.rotate.inner]
  rw [real_inner_comm (X.q t) (Z.q t)]
  change _ - (_ + _ * ‖Y.q t‖^2) = _ + _ - _ * ‖Y.q t‖^2
  ring

structure Moves (T i : ℝ) (X Y Z : Edge) : Prop where
  mass : 0 < i
  nonzero : X.q 0 ≠ 0
  speed : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X.q (X.u t) t
  accel : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X.u (vec T i X Y Z t) t

lemma Moves.project (h : Moves T i X Y Z) (g : Cycle X Y Z) :
    Law T i (X.skew Y) X.row Y.row Z.row := by
  refine ⟨h.mass,pow_pos (norm_pos_iff.mpr h.nonzero) _,?_,?_,?_⟩
  · exact h.speed.mono (fun _ ht => ht.norm_sq)
  · filter_upwards [h.speed,h.accel] with t hu hv
    have hd := hu.inner ℝ hv
    rw [g.force_proj,real_inner_self_eq_norm_sq,add_comm] at hd
    exact hd
  filter_upwards [h.accel] with t ht
  have hd := ht.norm_sq
  rw [g.work_proj] at hd
  exact hd

lemma spin_rate (g : Cycle X Y Z) (hx : Moves T i X Y Z) (hy : Moves T j Y Z X) :
    Rate (X.skew Y) (twist T i j X.row Y.row Z.row) := by
  filter_upwards [hx.speed,hx.accel,hy.speed,hy.accel] with t ha hb hc hd
  have hw := (ha.inner ℝ hd).sub (hb.inner ℝ hc)
  rw [add_comm _ ⟪X.u t,Y.u t⟫,add_sub_add_left_eq_sub] at hw
  rw [g.twist_proj] at hw
  exact hw

def record (X Y Z : Edge) : Shape := ⟨X.row,Y.row,Z.row,X.skew Y⟩

theorem projection (g : Cycle X Y Z) (hx : Moves T i X Y Z)
    (hy : Moves T j Y Z X) (hz : Moves T k Z X Y) : Dynamics T i j k (record X Y Z) := by
  have hy' := hy.project g.rotate
  have hz' := hz.project g.rotate.rotate
  rw [←g.skew] at hy'
  rw [←g.rotate.skew,←g.skew] at hz'
  exact ⟨hx.project g,hy',hz',spin_rate g hx hy⟩

end Distances.Sides

namespace Distances.Sides

open Distances.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}

lemma Cycle.vec_formula (h : Cycle X Y Z) (T i t : ℝ) :
    vec T i X Y Z t = (-(T-i)) • pull (X.q t) +
      i • (pull (Y.q t)+pull (Z.q t)) := by
  simp only [vec,along,across,factor,Edge.row,Real.sqrt_sq (norm_nonneg _),pull,
    inv_pow,h.sides]
  module

def a (q : Triple3) := q.2.1-q.1

def b (q : Triple3) := q.2.2-q.2.1

def c (q : Triple3) := q.1-q.2.2

lemma reverse (x y : E) : pull (x-y) = -pull (y-x) := by
  unfold pull
  rw [norm_sub_rev x y,←smul_neg,neg_sub]

def total (M : Masses) := M.G*M.total

def oppositeA (M : Masses) := M.G*M.m₃

def oppositeB (M : Masses) := M.G*M.m₁

def oppositeC (M : Masses) := M.G*M.m₂

lemma accelA (M : Masses) (P : Triple3) :
    a (M.accel P) = (-(total M-oppositeA M)) • pull (a P) +
      oppositeA M • (pull (b P)+pull (c P)) := by
  unfold a b c Masses.accel total oppositeA Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

lemma accelB (M : Masses) (P : Triple3) :
    b (M.accel P) = (-(total M-oppositeB M)) • pull (b P) +
      oppositeB M • (pull (c P)+pull (a P)) := by
  unfold a b c Masses.accel total oppositeB Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

lemma accelC (M : Masses) (P : Triple3) :
    c (M.accel P) = (-(total M-oppositeC M)) • pull (c P) +
      oppositeC M • (pull (a P)+pull (b P)) := by
  unfold a b c Masses.accel total oppositeC Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

def edge (u : Triple3 → E) (f : ℝ → Triple3) : Edge :=
  ⟨fun t => u (f t),fun t => u (deriv f t)⟩

def observed (f : ℝ → Triple3) :=
  record (edge a f) (edge b f) (edge c f)

lemma triangle (f : ℝ → Triple3) : Cycle (edge a f) (edge b f) (edge c f) := by
  constructor <;> intro t <;> simp only [edge,a,b,c] <;> abel

def LinearEdge (u : Triple3 → E) :=
  ∀ ⦃g : ℝ → Triple3⦄ ⦃V : Triple3⦄ ⦃t : ℝ⦄, HasDerivAt g V t →
    HasDerivAt (fun y => u (g y)) (u V) t

lemma linearA : LinearEdge a := by
  intro g w t ht
  obtain ⟨ha,hb,_⟩ := Signal.by_body ht
  exact hb.sub ha

lemma linearB : LinearEdge b := by
  intro g w t ht
  obtain ⟨_,hb,hc⟩ := Signal.by_body ht
  exact hc.sub hb

lemma linearC : LinearEdge c := by
  intro g w t ht
  obtain ⟨ha,_,hc⟩ := Signal.by_body ht
  exact ha.sub hc

lemma vector_motion (H : Arc M P V D f)
    {u v w : Triple3 → E} (h : Cycle (edge u f) (edge v f) (edge w f))
    (hl : LinearEdge u) (hu : u P ≠ 0) (hi : 0 < i)
    (he : ∀ Q, u (M.accel Q) = (-(total M-i)) • pull (u Q) + i • (pull (v Q)+pull (w Q))) :
    Moves (total M) i (edge u f) (edge v f) (edge w f) := by
  refine ⟨hi,by simpa only [edge,H.position] using hu,?_,?_⟩
  · filter_upwards [H.isOpen.mem_nhds H.origin] with t ht
    exact hl (H.laws _ ht).1.hasDerivAt
  filter_upwards [H.isOpen.mem_nhds H.origin] with t ht
  have hw := hl (H.laws _ ht).2
  rw [he] at hw
  rw [h.vec_formula]
  exact hw

theorem dynamics (H : Arc M P V D f) :
    Dynamics (total M) (oppositeA M) (oppositeB M) (oppositeC M) (observed f) := by
  obtain ⟨ha,hb,hc⟩ := (ordinary_edges _).mp (H.position ▸ H.ordinary 0 H.origin)
  have ht := triangle f
  exact projection ht
    (vector_motion H ht linearA ha (mul_pos M.grav M.h₃) (accelA M))
    (vector_motion H ht.rotate linearB hb (mul_pos M.grav M.h₁) (accelB M))
    (vector_motion H ht.rotate.rotate linearC hc (mul_pos M.grav M.h₂) (accelC M))

end Distances.Sides

end
end

/-! # The nine scalar data and the one remaining sign -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Distances.Sides

open Distances.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}
variable {p q : Shape} {x y : Row}

def Agree (D F : Set ℝ) (f g : ℝ → Triple3) :=
  ∀ t ∈ D ∩ F, distances (f t) = distances (g t)

/-- The value and derivatives up to n of each distance. No squared distances,
energy, angular momentum, velocities or direction measurements occur here. -/
def Observations (n : ℕ) (f g : ℝ → Triple3) :=
  ∀ i ≤ n,
    iteratedDeriv i (fun t => ‖(f t).2.1-(f t).1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.1-(g t).1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).2.2-(f t).2.1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.2-(g t).2.1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).1-(f t).2.2‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).1-(g t).2.2‖) 0

lemma sqrt_row {X Y : Edge} (hx : 0 < X.row.s 0)
    (hs : Same n X.row.s Y.row.s) :
    Same n (fun t => ‖X.q t‖) (fun t => ‖Y.q t‖) := by
  simpa only [Edge.row,Real.sqrt_sq (norm_nonneg _)] using hs.root hx

lemma observe (P : Dynamics T i j k (observed f))
    (h : Three n (observed f) (observed g)) : Observations n f g := by
  have ha := sqrt_row P.first.pos h.a
  have hb := sqrt_row P.second.pos h.b
  have hc := sqrt_row P.third.pos h.c
  exact fun m hm => ⟨ha.jets _ hm,hb.jets _ hm,hc.jets _ hm⟩

lemma convert_obs (H : Dynamics T i j k (observed f))
    (K : Dynamics T i j k (observed g))
    (h : Observations n f g) : Three n (observed f) (observed g) := by
  have r := (H.regular n).1.sizes
  have s := (K.regular n).1.sizes
  have hh {x y : Trace} (a : Same n x x) (b : Same n y y)
      (he : ∀ m ≤ n, iteratedDeriv m x 0 = iteratedDeriv m y 0) :
      Same n (fun t => x t ^ 2) (fun t => y t ^ 2) :=
    Same.sq ⟨a.left,b.left,he⟩
  exact ⟨hh (sqrt_row H.first.pos r.a) (sqrt_row K.first.pos s.a) (fun m hm => (h m hm).1),
    hh (sqrt_row H.second.pos r.b) (sqrt_row K.second.pos s.b) (fun m hm => (h m hm).2.1),
    hh (sqrt_row H.third.pos r.c) (sqrt_row K.third.pos s.c) (fun m hm => (h m hm).2.2)⟩

theorem Agree.tests (h : Agree D F f g) (H : Arc M P V D f) (K : Arc M Q W F g)
    (n : ℕ) : Observations n f g := by
  have hm := (H.isOpen.inter K.isOpen).mem_nhds (show (0 : ℝ) ∈ D ∩ F from ⟨H.origin,K.origin⟩)
  have hh (u : ℝ × ℝ × ℝ → ℝ) :
      (fun t => u (distances (f t))) =ᶠ[𝓝 (0:ℝ)] fun t => u (distances (g t)) :=
    eventually_of_mem hm fun t ht => congrArg u (h t ht)
  exact fun i _ => ⟨(hh Prod.fst).iteratedDeriv_eq i,
    (hh fun x => x.2.1).iteratedDeriv_eq i,(hh fun x => x.2.2).iteratedDeriv_eq i⟩

def snapshot (x : Row) := (x.s 0,x.h 0,x.v 0)

def data (u v : E) := (⟪u,u⟫,⟪u,v⟫,⟪v,v⟫)

def rows (P V : Triple3) :=
  (data (a P) (a V),data (b P) (b V),data (c P) (c V))

def skew (P V : Triple3) : ℝ := ⟪a P,b V⟫ - ⟪a V,b P⟫

def Uniform (P V : Triple3) :=
  (rows P V).1 = (rows P V).2.1 ∧ (rows P V).2.1 = (rows P V).2.2

/-- Nine quadratic comparisons and, unless all three rows coincide, one more.
The test does not use the masses, gravity or any evaluation of a solution. -/
def Match (P V Q W : Triple3) :=
  rows P V = rows Q W ∧ (skew P V = skew Q W ∨ Uniform P V)

lemma close_iff : Close 0 x y ↔ snapshot x = snapshot y := by
  simp only [snapshot,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.s.value,h.h.value,h.v.value⟩,
    fun h => ⟨.zero h.1,.zero h.2.1,.zero h.2.2⟩⟩

def triple (p : Shape) := (snapshot p.a,snapshot p.b,snapshot p.c)

lemma rows_iff : Rows 0 p q ↔ triple p = triple q := by
  simp only [triple,Prod.mk.injEq,←close_iff]
  exact ⟨fun h => ⟨h.a,h.b,h.c⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

lemma triple_inputs (H : Arc M P V D f) : triple (observed f) = rows P V := by
  simp only [triple,observed,snapshot,record,Edge.row,edge,H.position,H.velocity.deriv,
    rows,data,real_inner_self_eq_norm_sq]

lemma skew_inputs (H : Arc M P V D f) : (observed f).d 0 = skew P V := by
  simp only [observed,record,Edge.skew,edge,H.position,H.velocity.deriv,skew]

lemma uniform_inputs (H : Arc M P V D f) : EqualRows (observed f) ↔ Uniform P V := by
  rw [Uniform,←triple_inputs H,EqualRows,close_iff,close_iff]
  rfl

/-- All three squared distances coincide. -/
def Equilateral (P : Triple3) : Prop :=
  ‖P.2.1-P.1‖^2 = ‖P.2.2-P.2.1‖^2 ∧
    ‖P.2.2-P.2.1‖^2 = ‖P.1-P.2.2‖^2

/-- The rates of change of the three squared distances coincide at launch. -/
def EqualRates (f : ℝ → Triple3) : Prop :=
  deriv (fun t => ‖(f t).2.1-(f t).1‖^2) 0 =
    deriv (fun t => ‖(f t).2.2-(f t).2.1‖^2) 0 ∧
  deriv (fun t => ‖(f t).2.2-(f t).2.1‖^2) 0 =
    deriv (fun t => ‖(f t).1-(f t).2.2‖^2) 0

end Distances.Sides

end
end

/-! # Local invariance under a tangent vector field -/
public section
noncomputable section
open Set Filter
open scoped Topology

namespace Distances.Sides.Direct

/-- Near an ordinary point the integral curve stays in a linear subspace
if the field maps the subspace to itself. Only local smoothness is used. -/
theorem tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Submodule ℝ E} {X : E → E} {z : ℝ → E} {t : ℝ}
    (inv : ∀ x ∈ S, X x ∈ S) (sm : ContDiffAt ℝ 1 X (z t))
    (sol : ∀ᶠ s in 𝓝 t, HasDerivAt z (X (z s)) s) (at_t : z t ∈ S) :
    ∀ᶠ s in 𝓝 t, z s ∈ S := by
  have := FiniteDimensional.completeSpace ℝ S
  obtain ⟨U,hu⟩ := S.exists_isCompl
  let r : E →L[ℝ] S := (S.projectionOnto U hu).toContinuousLinearMap
  let p : S := ⟨z t,at_t⟩
  let Y (x : S) := r (X x)
  have hY : ContDiffAt ℝ 1 Y p :=
    r.contDiff.contDiffAt.comp p (sm.comp p S.subtypeL.contDiff.contDiffAt)
  obtain ⟨y,hy,δ,hδ,dy⟩ := hY.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have near : ∀ᶠ s in 𝓝 t, HasDerivAt (fun u => (y u : E)) (X (y s)) s := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with s hs
    have h : (Y (y s) : E) = X (y s) :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hu (inv _ (y s).property))
    rw [← h]
    exact S.subtypeL.hasFDerivAt.comp_hasDerivAt s (dy s hs)
  have init : z t = (y t : E) := by rw [hy]
  obtain ⟨K,A,hA,hK⟩ := sm.exists_lipschitzOnWith
  have eq : z =ᶠ[𝓝 t] fun s => (y s : E) := by
    apply ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => A)
      (K := K) (Eventually.of_forall (fun _ => hK)) _ _ init
    · exact sol.and (sol.self_of_nhds.continuousAt.preimage_mem_nhds hA)
    · rw [init] at hA
      exact near.and (near.self_of_nhds.continuousAt.preimage_mem_nhds hA)
  exact eq.mono fun s hs => hs.symm ▸ (y s).property

end Distances.Sides.Direct

end
end

/-! # The linear space traced by a pair of equilateral solutions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Distances.Sides.Direct
open Distances.Release
variable {M : Masses} {P V Q W R : Triple3} {r : ℝ}

def edges : Triple3 →ₗ[ℝ] Triple3 where
  toFun p := (a p,b p,c p)
  map_add' p q := by
    simp only [a,b,c,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    exact ⟨by module,by module,by module⟩
  map_smul' s p := by
    simp only [a,b,c,Prod.smul_fst,Prod.smul_snd,smul_sub, RingHom.id_apply,Prod.smul_mk]

abbrev Pair := Triple3 × Triple3

/-- Both triangles use the same two scalar coefficients. Each may translate
independently because the map to oriented edges kills translations. -/
def space (P V Q W : Triple3) : Submodule ℝ Pair :=
  (Submodule.span ℝ ({(edges P,edges Q),(edges V,edges W)} : Set Pair)).comap
    (edges.prodMap edges)

def length (i j : ℝ) (d : ℝ × ℝ × ℝ) :=
  Real.sqrt (i^2*d.1 + 2*i*j*d.2.1 + j^2*d.2.2)

lemma edge_length (i j : ℝ) (u v : E) :
    ‖i • u + j • v‖ = length i j (data u v) := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq]
  simp only [length,data,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm v u]
  congr 1
  ring

lemma triangle_lengths {i j : ℝ} (h : i • edges P + j • edges V = edges R) :
    distances R = (length i j (rows P V).1, length i j (rows P V).2.1,
        length i j (rows P V).2.2) := by
  change (‖(edges R).1‖,‖(edges R).2.1‖,‖(edges R).2.2‖) = _
  rw [← h]
  exact Prod.ext (edge_length i j (a P) (a V)) (Prod.ext (edge_length i j (b P) (b V))
    (edge_length i j (c P) (c V)))

lemma common (hu : Uniform P V) (he : rows P V = rows Q W)
    {z : Pair} (hz : z ∈ space P V Q W) :
    ∃ r, distances z.1 = (r,r,r) ∧ distances z.2 = (r,r,r) := by
  obtain ⟨i,j,h⟩ := Submodule.mem_span_pair.mp (show (edges z.1,edges z.2) ∈
    Submodule.span ℝ ({(edges P,edges Q),(edges V,edges W)} : Set Pair) from hz)
  refine ⟨length i j (rows P V).1,?_,?_⟩
  · rw [triangle_lengths (P := P) (V := V) (i := i) (j := j) (congrArg Prod.fst h),
      ← hu.2,← hu.1]
  · rw [triangle_lengths (P := Q) (V := W) (i := i) (j := j) (congrArg Prod.snd h),
      ← he,← hu.2,← hu.1]

lemma acceleration (M : Masses) (h : distances P = (r,r,r)) :
    edges (M.accel P) = (-total M * (r^3)⁻¹) • edges P := by
  simp only [distances,Prod.mk.injEq] at h
  let k := -total M * (r^3)⁻¹
  change (a (M.accel P),b (M.accel P),c (M.accel P)) = (k • a P,k • b P,k • c P)
  rw [accelA,accelB,accelC]
  simp only [a,b,c,pull,h.1,h.2.1,h.2.2,Prod.mk.injEq]
  unfold k
  exact ⟨by module,by module,by module⟩

lemma stable (M : Masses) (hu : Uniform P V) (he : rows P V = rows Q W)
    {z : Pair} (hz : z ∈ space P V Q W) :
    (M.accel z.1,M.accel z.2) ∈ space P V Q W := by
  obtain ⟨r,ha,hb⟩ := common hu he hz
  rw [space, Submodule.mem_comap,LinearMap.prodMap_apply]
  dsimp only
  rw [acceleration M ha,acceleration M hb]
  exact Submodule.smul_mem _ _ (show (edges z.1,edges z.2) ∈
    Submodule.span ℝ ({(edges P,edges Q),(edges V,edges W)} : Set Pair) from hz)

end Distances.Sides.Direct

end
end

/-! # Propagation on the common time interval -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Distances.Sides.Direct
open Distances.Release
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ}

open scoped RealInnerProductSpace

/-- Equal Gram matrices allow a single orthogonal map even when the vectors
are linearly dependent. Each new reflection fixes the previous images. -/
lemma finite_alignment {ι : Type} (X Y : ι → E) (h : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫)
    (s : Finset ι) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, R (X i) = Y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨R,hr⟩ := ih
    let T := (Submodule.span ℝ ({R (X i)-Y i} : Set E))ᗮ
    refine ⟨R.trans T.reflection,?_⟩
    intro j hj
    change T.reflection (R (X j)) = Y j
    rcases Finset.mem_insert.mp hj with rfl|hh
    · have hm := h j j
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hm
      exact Submodule.reflection_sub ((R.norm_map _).trans
        ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm))
    have he : T.reflection (R (X j)) = R (X j) := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_right,R.inner_map_map,h,hr j hh,sub_self]
    exact he.trans (hr j hh)

theorem alignment {ι : Type} [Fintype ι] (X Y : ι → E)
    (h : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i, R (X i) = Y i := by
  obtain ⟨R,hr⟩ := finite_alignment X Y h Finset.univ
  exact ⟨R,fun i => hr i (Finset.mem_univ _)⟩

/-- Index the two directed position edges and their relative velocities. -/
def vectors (P V : Triple3) : Fin 4 → E := ![a P,b P,a V,b V]

def half (P V Q W : Triple3) := (skew P V - skew Q W)/2

def entry (i j : Fin 4) (t : ℝ) : ℝ :=
  if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 then t
  else if i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 then -t else 0

lemma last (P : Triple3) : c P = -(a P + b P) := by
  unfold a b c
  abel

/-- With the nine readings fixed the Gram matrix depends affinely on one scalar. -/
theorem difference (h : rows P V = rows Q W) (i j : Fin 4) :
    ⟪vectors P V i,vectors P V j⟫ - ⟪vectors Q W i,vectors Q W j⟫ =
      entry i j (half P V Q W) := by
  simp only [rows,data,Prod.mk.injEq] at h
  rcases h with ⟨⟨aa,av,vv⟩,⟨bb,bw,ww⟩,cc,cw,zz⟩
  simp only [last,inner_neg_left,inner_neg_right,inner_add_left,
    inner_add_right] at cc cw zz
  rw [real_inner_comm (a P) (b P),real_inner_comm (a Q) (b Q)] at cc
  rw [real_inner_comm (a V) (b V),real_inner_comm (a W) (b W)] at zz
  rw [real_inner_comm (a V) (b P),real_inner_comm (a W) (b Q)] at cw
  have ab : ⟪a P,b P⟫ = ⟪a Q,b Q⟫ := by linarith only [aa,bb,cc]
  have vw : ⟪a V,b V⟫ = ⟪a W,b W⟫ := by linarith only [vv,ww,zz]
  have aw : ⟪a P,b V⟫ - ⟪a Q,b W⟫ = half P V Q W := by
    unfold half skew
    linarith only [av,bw,cw]
  have vb : ⟪a V,b P⟫ - ⟪a W,b Q⟫ = -half P V Q W := by
    unfold half skew
    linarith only [av,bw,cw]
  simp only [real_inner_self_eq_norm_sq] at aa bb vv ww
  fin_cases i <;> fin_cases j <;>
    simp [vectors,entry,aa,bb,vv,ww,ab,av,bw,vw,aw,vb,real_inner_comm (a P) (b P),
      real_inner_comm (a Q) (b Q),real_inner_comm (a P) (a V),real_inner_comm (a Q) (a W),
      real_inner_comm (b P) (b V),real_inner_comm (b Q) (b W),
      real_inner_comm (a V) (b V),real_inner_comm (a W) (b W),
      real_inner_comm (a P) (b V),real_inner_comm (a Q) (b W),
      real_inner_comm (a V) (b P),real_inner_comm (a W) (b Q)]

theorem gram (h : rows P V = rows Q W) (hs : skew P V = skew Q W) :
    ∀ i j, ⟪vectors P V i,vectors P V j⟫ = ⟪vectors Q W i,vectors Q W j⟫ := by
  intro i j
  apply sub_eq_zero.mp
  rw [difference h]
  simp [entry,half,hs]

lemma initial (P V Q W : Triple3) :
    (P,Q) ∈ space P V Q W ∧ (V,W) ∈ space P V Q W := by
  unfold space
  rw [Submodule.mem_comap,Submodule.mem_comap]
  exact ⟨Submodule.subset_span (by left; rfl),Submodule.subset_span (by right; rfl)⟩

/-- Under a rigid change of axes each of the directed edges is transported.
This is a linear condition on a pair of triangles, translations included. -/
def frame (R : E ≃ₗᵢ[ℝ] E) : Submodule ℝ Pair :=
  let A := R.toLinearEquiv.toLinearMap
  (A.prodMap (A.prodMap A)).graph.comap (edges.prodMap edges)

lemma frame_iff (R : E ≃ₗᵢ[ℝ] E) :
    (P,Q) ∈ frame R ↔ R (a P) = a Q ∧ R (b P) = b Q ∧ R (c P) = c Q := by
  rw [frame,Submodule.mem_comap,LinearMap.mem_graph_iff]
  change (a Q,b Q,c Q) = (R (a P), R (b P), R (c P)) ↔ _
  rw [eq_comm,Prod.mk.injEq,Prod.mk.injEq]

lemma in_frame (R : E ≃ₗᵢ[ℝ] E) (h : R (a P) = a Q) (k : R (b P) = b Q) :
    (P,Q) ∈ frame R :=
  (frame_iff R).mpr ⟨h,k,by rw [last,last,map_neg,map_add,h,k]⟩

lemma stable_frame (M : Masses) (R : E ≃ₗᵢ[ℝ] E) {z : Pair} (hz : z ∈ frame R) :
    (M.accel z.1,M.accel z.2) ∈ frame R := by
  obtain ⟨h,k,l⟩ := (frame_iff R).mp hz
  have hp (x : E) : R (pull x) = pull (R x) := by simp [pull]
  apply in_frame <;> simp only [accelA,accelB,map_add,map_smul,hp,h,k,l]

theorem invariant (M : Masses) (e : Match P V Q W) :
    ∃ L : Submodule ℝ Pair, (P,Q) ∈ L ∧ (V,W) ∈ L ∧
      (∀ z ∈ L, (M.accel z.1,M.accel z.2) ∈ L) ∧
      (∀ z ∈ L, distances z.1 = distances z.2) := by
  rcases e with ⟨hr,hs|hu⟩
  · obtain ⟨R,hR⟩ := alignment _ _ (gram hr hs)
    refine ⟨frame R,in_frame R (hR 0) (hR 1),in_frame R (hR 2) (hR 3),fun _ => stable_frame M R,?_⟩
    intro z hz
    obtain ⟨h,k,l⟩ := (frame_iff R).mp hz
    change (‖a z.1‖,‖b z.1‖,‖c z.1‖) = (‖a z.2‖,‖b z.2‖,‖c z.2‖)
    rw [←h,←k,←l,R.norm_map,R.norm_map,R.norm_map]
  obtain ⟨x,y⟩ := initial P V Q W
  refine ⟨_,x,y,fun _ => stable M hu hr,?_⟩
  intro z hz
  obtain ⟨_,h,k⟩ := common hu hr hz
  exact h.trans k.symm

def field (M : Masses) (z : Pair × Pair) : Pair × Pair :=
  (z.2,M.accel z.1.1,M.accel z.1.2)

def path (f g : ℝ → Triple3) (s : ℝ) : Pair × Pair :=
  ((f s,g s),deriv f s,deriv g s)

lemma realize (H : Arc M P V D f) (K : Arc M Q W F g) (e : Match P V Q W) :
    Agree D F f g := by
  obtain ⟨L,p,v,maps,len⟩ := invariant M e
  have inv (z : Pair × Pair) (hz : z ∈ L.prod L) : field M z ∈ L.prod L :=
    ⟨hz.2,maps _ hz.1⟩
  let good (s : ℝ) := path f g s ∈ L.prod L
  have local_iff (s : ℝ) (hs : s ∈ D ∩ F) : ∀ᶠ u in 𝓝 s, good s ↔ good u := by
    have sol : ∀ᶠ u in 𝓝 s, HasDerivAt (path f g) (field M (path f g u)) u := by
      filter_upwards [H.isOpen.mem_nhds hs.1,K.isOpen.mem_nhds hs.2] with u h k
      obtain ⟨df,ddf⟩ := H.laws _ h
      obtain ⟨dg,ddg⟩ := K.laws _ k
      exact (df.hasDerivAt.prodMk dg.hasDerivAt).prodMk (ddf.prodMk ddg)
    by_cases ok : good s
    · have sm : ContDiffAt ℝ 1 (field M) (path f g s) :=
        contDiffAt_snd.prodMk (((accel_regular M (H.ordinary s hs.1)).comp
          (f := fun z : Pair × Pair => z.1.1) (path f g s) contDiffAt_fst.fst).prodMk
          ((accel_regular M (K.ordinary s hs.2)).comp
            (f := fun z : Pair × Pair => z.1.2) (path f g s) contDiffAt_fst.snd))
      exact (tangent inv sm sol ok).mono fun _ h => iff_of_true ok h
    have near := sol.self_of_nhds.continuousAt.preimage_mem_nhds
      ((L.prod L).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds ok)
    exact eventually_of_mem near fun _ h => iff_of_false ok h
  have ht : good 0 := by
    change (f 0,g 0) ∈ L ∧ (deriv f 0,deriv g 0) ∈ L
    rw [H.position,K.position,H.velocity.deriv,K.velocity.deriv]
    exact ⟨p,v⟩
  intro t hs
  have hc := (H.interval.ordConnected.inter K.interval.ordConnected).isPreconnected
  have eq := hc.induction₂ (fun s u => good s ↔ good u)
    (fun s h => (local_iff s h).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (show 0 ∈ D ∩ F from ⟨H.origin,K.origin⟩) hs
  exact len (f t,g t) (eq.mp ht).1

lemma launch (H : Arc M P V D f) (K : Arc M Q W F g) :
    Observations 5 f g ↔ Match P V Q W := by
  have hf := dynamics H
  have hg := dynamics K
  rw [←show Three 5 (observed f) (observed g) ↔ Observations 5 f g from
    ⟨observe hf,convert_obs hf hg⟩,compare_all hf hg,rows_iff,triple_inputs H,triple_inputs K,
    skew_inputs H,skew_inputs K,uniform_inputs H,Match]

end Distances.Sides.Direct

namespace Distances.Sides
open Direct
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}

theorem five (H : Arc M P V D f) (K : Arc M Q W F g) :
    Observations 5 f g ↔ Agree D F f g :=
  ⟨fun h => realize H K ((launch H K).mp h),fun h => h.tests H K 5⟩

theorem inputs (H : Arc M P V D f) (K : Arc M Q W F g) :
    Match P V Q W ↔ Agree D F f g :=
  ⟨realize H K,fun h => (launch H K).mp (h.tests H K 5)⟩

variable (H : Arc M P V D f) (K : Arc M Q W F g)
include H K

theorem earlier (hne : ¬ EqualLengths n (observed f)) :
    Observations (n+3) f g ↔ Agree D F f g := by
  refine ⟨?_,fun h => h.tests H K (n+3)⟩
  intro h
  have hf := dynamics H
  have hg := dynamics K
  obtain ⟨hr,hs⟩ := (compare_orders hf hg).mp (convert_obs hf hg h)
  rw [rows_iff,triple_inputs H,triple_inputs K] at hr
  rw [skew_inputs H,skew_inputs K] at hs
  exact realize H K ⟨hr,Or.inl (hs.resolve_right hne)⟩

theorem three (hne : ¬Equilateral P) : Observations 3 f g ↔ Agree D F f g := by
  apply earlier (n := 0) H K
  intro h
  apply hne
  rw [← H.position]
  exact ⟨h.ab.value,h.bc.value⟩

theorem four (hne : ¬EqualRates f) : Observations 4 f g ↔ Agree D F f g := by
  apply earlier (n := 1) H K
  intro h
  apply hne
  have ha := h.ab.jets 1 le_rfl
  have hb := h.bc.jets 1 le_rfl
  rw [iteratedDeriv_one,iteratedDeriv_one] at ha hb
  exact ⟨ha,hb⟩

end Distances.Sides

end
end

/-! # Geometry of the starting configuration -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Distances.Sides

variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {X Y : E} {n : ℕ}

/-- Squared area of the parallelogram on the two edges. -/
def area (X Y : E) := ⟪X,X⟫*⟪Y,Y⟫-⟪X,Y⟫^2

def Collinear (P : Triple3) : Prop := ∃ r : ℝ, b P = r • a P

lemma positive_a (hp : Sundman.ordinary P) : 0 < ⟪a P,a P⟫ :=
  real_inner_self_pos.mpr ((ordinary_edges P).mp hp).1

lemma area_zero (hx : 0 < ⟪X,X⟫) :
    area X Y = 0 ↔ ∃ r : ℝ, Y = r • X := by
  constructor
  · intro h
    have e : ⟪X,X⟫ • Y - ⟪X,Y⟫ • X = 0 := by
      rw [← @inner_self_eq_zero ℝ]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm X Y]
      unfold area at h
      linear_combination ⟪X,X⟫ * h
    refine ⟨⟪X,X⟫⁻¹*⟪X,Y⟫,?_⟩
    rw [mul_smul,←sub_eq_zero.mp e,inv_smul_smul₀ hx.ne']
  rintro ⟨r,rfl⟩
  simp only [area,real_inner_smul_left,real_inner_smul_right]
  ring

lemma not_flat (hp : Sundman.ordinary P) (he : Equilateral P) : ¬Collinear P := by
  have ha := positive_a hp
  have hb : ⟪a P,a P⟫ = ⟪b P,b P⟫ := by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact he.1
  have hc : ⟪b P,b P⟫ = ⟪c P,c P⟫ := by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact he.2
  rw [Direct.last] at hc
  simp only [inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,
    real_inner_comm (a P) (b P),←hb] at hc
  have hd : ⟪a P,b P⟫ = -⟪a P,a P⟫/2 := by linarith
  intro h
  have h0 := (area_zero (Y := b P) ha).mpr h
  rw [area,←hb,hd] at h0
  nlinarith [sq_pos_of_pos ha]

/-- Collinearity removes the missing mixed product. The second triangle
is not assumed to have the same placement as the first. -/
lemma flat_skew (hc : Collinear P)
    (h : rows P V = rows Q W) : skew P V = skew Q W := by
  obtain ⟨r,hr⟩ := hc
  have same (i j : Fin 4) := Direct.difference h i j
  have aa := same 0 0
  have ab := same 0 1
  have bb := same 1 1
  have av := same 2 0
  have bv := same 2 1
  simp [Direct.vectors,Direct.entry,hr,real_inner_smul_right] at aa ab bb av bv
  have hq : b Q = r • a Q := by
    apply sub_eq_zero.mp
    rw [← @inner_self_eq_zero ℝ]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (a Q) (b Q)]
    simp only [real_inner_self_eq_norm_sq]
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at bb
    linear_combination -bb - r^2 * aa + 2*r * ab
  rw [hq,real_inner_smul_right] at bv
  unfold Direct.half at bv
  linarith [congrArg (fun u => r*u) av]

end Distances.Sides

end
end

/-! # A rotation with an optional translation along its axis -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace Distances.Sides.Turn

variable {P : Triple3} {X Y : E}

def cross (X Y : E) : E :=
  !₂[X 1*Y 2-X 2*Y 1,X 2*Y 0-X 0*Y 2,X 0*Y 1-X 1*Y 0]

lemma cycle (X Y Z : E) : ⟪X,cross Y Z⟫ = ⟪Y,cross Z X⟫ := by
  simp [dot3,cross]
  ring

lemma ortho (X Y : E) : ⟪X,cross X Y⟫ = 0 := by
  simp [dot3,cross]
  ring

lemma swap (X Y : E) : cross X Y = -cross Y X := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

lemma add (Z X Y : E) : cross Z (X+Y) = cross Z X + cross Z Y := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

lemma square (X Y : E) : ⟪cross X Y,cross X Y⟫ = area X Y := by
  simp [dot3,area,cross,norm3]
  ring

/-- Put the origin of the velocity coordinates at the first body. -/
def pack (U V : E) : Triple3 := (0,U,U+V)

lemma first (U V : E) : a (pack U V) = U := sub_zero _
lemma second (U V : E) : b (pack U V) = V := add_sub_cancel_left _ _
lemma third (U V : E) : c (pack U V) = -(U+V) := zero_sub _

/-- Half the derivatives of the squared distances. Since the sides are
positive, these and the sides determine the ordinary distance rates. -/
def rates (P V : Triple3) := (⟪a P,a V⟫,⟪b P,b V⟫,⟪c P,c V⟫)

abbrev Rates := ℝ × ℝ × ℝ

/-- The only restriction on the three readings comes from differentiating
a signed length equality at a collinear triangle. -/
def Feasible (P : Triple3) (r : Rates) : Prop :=
  ∀ t : ℝ, b P = t • a P → t*r.2.2 = (1+t)*(t*r.1+r.2.1)

lemma necessary (P V : Triple3) : Feasible P (rates P V) := by
  intro t ht
  simp only [rates,Direct.last,ht,inner_neg_left,inner_neg_right,inner_add_left,
    inner_add_right,real_inner_smul_left]
  ring

lemma off_axis (hp : Sundman.ordinary P) :
    ∃ z : E, ⟪a P,z⟫ = 0 ∧ 0 < ⟪z,z⟫ := by
  have pick : ∃ z, area (a P) z ≠ 0 := by
    by_contra! h
    have e := h !₂[1,0,0]
    have f := h !₂[0,1,0]
    have g := h !₂[0,0,1]
    have a := positive_a hp
    simp [area,dot3,norm3] at e f g a
    linarith
  obtain ⟨z,hz⟩ := pick
  refine ⟨cross (a P) z,ortho _ _,(real_inner_self_nonneg).lt_of_ne ?_⟩
  rwa [square,ne_comm]

variable {r : Rates}

/-- Two different velocity triples along the same line, except for a single
transverse component. This component is invisible in the first derivatives. -/
lemma along_line (hp : Sundman.ordinary P) (hc : Collinear P) (hr : Feasible P r) :
    ∃ V W, rates P V = r ∧ rates P W = r ∧ rows P V ≠ rows P W := by
  obtain ⟨t,ht⟩ := hc
  have hn : t ≠ 0 := by
    intro e
    apply ((ordinary_edges P).mp hp).2.1
    change b P = 0
    rw [ht,e,zero_smul]
  have ha := (positive_a hp).ne'
  let U := (r.1/⟪a P,a P⟫) • a P
  let V := (r.2.1/(t*⟪a P,a P⟫)) • a P
  have hu : ⟪a P,U⟫ = r.1 := by unfold U; rw [real_inner_smul_right,div_mul_cancel₀ _ ha]
  have hv : ⟪a P,V⟫ = r.2.1/t := by
    unfold V
    rw [real_inner_smul_right,← div_div,div_mul_cancel₀ _ ha]
  have same {B : E} (h : ⟪a P,B⟫ = r.1) : rates P (pack B V) = r := by
    rw [rates,first,second,third,Direct.last,ht]
    simp only [inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
      h,hv]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact mul_div_cancel₀ _ hn
    change -(-(r.1+t*r.1) + -(r.2.1/t + t*(r.2.1/t))) = _
    field_simp
    linear_combination -(hr t ht)
  obtain ⟨z,hz,hz'⟩ := off_axis hp
  refine ⟨pack U V,pack (U+z) V,same hu,same (by rw [inner_add_right,hu,hz,add_zero]),?_⟩
  intro e
  have d := congrArg (fun v => v.1.2.2) e
  have o : ⟪U,z⟫ = 0 := by unfold U; rw [real_inner_smul_left,hz,mul_zero]
  simp only [rows,data,first,inner_add_left,inner_add_right,real_inner_comm U z,o] at d
  linarith

/-- On a noncollinear triangle choose the axis with projections 1,1,-2
on the successive edges and nonzero normal component. -/
lemma direction (hp : Sundman.ordinary P) (hc : ¬Collinear P) :
    ∃ z : E, ⟪a P,z⟫ = 1 ∧ ⟪b P,z⟫ = 1 ∧ ⟪c P,z⟫ = -2 ∧ ⟪z,cross (a P) (b P)⟫ ≠ 0 := by
  let X := a P
  let Y := b P
  have hd : area X Y ≠ 0 := mt (area_zero (positive_a hp)).mp hc
  let U := (⟪Y,Y⟫-⟪X,Y⟫) • X + (⟪X,X⟫-⟪X,Y⟫) • Y
  let z := (area X Y)⁻¹ • U + cross X Y
  have o : ⟪Y,cross X Y⟫ = 0 := by rw [swap,inner_neg_right,ortho,neg_zero]
  have x : ⟪X,z⟫ = 1 := by
    suffices ⟪X,U⟫ = area X Y by
      unfold z
      rw [inner_add_right,ortho,real_inner_smul_right,this,
        inv_mul_cancel₀ hd,add_zero]
    simp only [U,area,inner_add_right,real_inner_smul_right]
    ring
  have y : ⟪Y,z⟫ = 1 := by
    suffices ⟪Y,U⟫ = area X Y by
      unfold z
      rw [inner_add_right,o,real_inner_smul_right,this,
        inv_mul_cancel₀ hd,add_zero]
    simp only [U,area,inner_add_right,real_inner_smul_right,real_inner_comm X Y]
    ring
  refine ⟨z,x,y,?_,?_⟩
  · rw [Direct.last,inner_neg_left,inner_add_left,x,y]
    norm_num
  change ⟪z,cross X Y⟫ ≠ 0
  simp only [z,U,inner_add_left,real_inner_smul_left,ortho,o,square,mul_zero,zero_add]
  exact hd

/-- A dilation, an axial component and a rigid rotation. -/
def change (z X : E) (q l s : ℝ) := q • X + l • z + s • cross z X

def trial (P : Triple3) (z : E) (q l m s : ℝ) :=
  pack (change z (a P) q l s) (change z (b P) q m s)

lemma closing (P : Triple3) (z : E) (q l m s : ℝ) :
    c (trial P z q l m s) = change z (c P) q (-(l+m)) s := by
  have neg : cross z (-(a P+b P)) = -cross z (a P+b P) := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [trial,third,Direct.last P]
  unfold change
  rw [neg,add]
  module

/-- The two readings which involve velocity are even in s. -/
lemma datum (X z : E) (q l s : ℝ) :
    data X (change z X q l s) =
      (⟪X,X⟫, q*⟪X,X⟫+l*⟪X,z⟫,
       q^2*⟪X,X⟫+2*q*l*⟪X,z⟫+l^2*⟪z,z⟫+s^2*area z X) := by
  have hz : ⟪X,cross z X⟫ = 0 := by rw [swap,inner_neg_right,ortho,neg_zero]
  simp only [data,change,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm z (cross z X),real_inner_comm X (cross z X),real_inner_comm X z,
    hz,ortho,square,Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring⟩

lemma equal_rows (P : Triple3) (z : E) (q l m : ℝ) :
    rows P (trial P z q l m 1) = rows P (trial P z q l m (-1)) := by
  rw [rows,rows,closing,closing]
  simp only [trial,first,second,datum,neg_sq]

lemma different (P : Triple3) (z : E) (q l m : ℝ) (h : ⟪z,cross (a P) (b P)⟫ ≠ 0) :
    skew P (trial P z q l m 1) ≠ skew P (trial P z q l m (-1)) := by
  simp only [skew,trial,first,second,change,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (b P) (cross z (a P)),
    cycle (a P) z (b P),cycle (b P) z (a P),swap (b P) (a P),inner_neg_right]
  intro e
  exact h (by linarith)

lemma away (P : Triple3) (z : E) (q l m : ℝ)
    (ha : ⟪a P,z⟫ = 1) (hb : ⟪b P,z⟫ = 1) (hc : ⟪c P,z⟫ = -2) :
    ¬Uniform P (trial P z q l m 1) := by
  intro h
  rw [Uniform,rows,closing] at h
  simp only [trial,first,second,datum,Prod.mk.injEq,ha,hb,hc] at h
  obtain ⟨⟨ab,u,_⟩,bc,v,t⟩ := h
  rw [ab] at u
  rw [bc] at v
  have x : l=0 := by linarith
  have y : m=0 := by linarith
  rw [area,area,real_inner_comm (b P) z,real_inner_comm (c P) z,hb,hc,bc,x,y] at t
  linarith

lemma projection (P : Triple3) (z : E) (q l m s : ℝ)
    (ha : ⟪a P,z⟫ = 1) (hb : ⟪b P,z⟫ = 1) (hc : ⟪c P,z⟫ = -2) :
    rates P (trial P z q l m s) =
    (q*⟪a P,a P⟫+l,q*⟪b P,b P⟫+m,q*⟪c P,c P⟫+2*(l+m)) := by
  have e (X : E) (u : ℝ) :
      ⟪X,change z X q u s⟫ = q*⟪X,X⟫ + u*⟪X,z⟫ :=
    congrArg (fun v => v.2.1) (datum X z q u s)
  rw [rates,closing,trial,first,second,e,e,e,ha,hb,hc]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

/-- Every noncollinear release admits two velocity triples with the given
rates. The rows agree, yet the skew differs and the rows are not uniform. -/
theorem alternatives (hp : Sundman.ordinary P) (hn : ¬Collinear P) (r : Rates) :
    ∃ V W, rates P V = r ∧ rates P W = r ∧ rows P V = rows P W ∧
      skew P V ≠ skew P W ∧ ¬Uniform P V := by
  obtain ⟨z,x,y,w,d⟩ := direction hp hn
  let A := ⟪a P,a P⟫
  let B := ⟪b P,b P⟫
  let C := ⟪c P,c P⟫
  have h : 0 < 2*A+2*B-C := by
    have e : 2*A+2*B-C = ⟪a P-b P,a P-b P⟫ := by
      simp only [A,B,C,Direct.last,inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right]
      ring
    rw [e]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr fun eq => hn ⟨1,by rw [one_smul,eq]⟩)
  let q := (2*r.1+2*r.2.1-r.2.2)/(2*A+2*B-C)
  let l := r.1-q*A
  let m := r.2.1-q*B
  have same (s : ℝ) : rates P (trial P z q l m s) = r := by
    rw [projection _ _ _ _ _ _ x y w]
    change (q*A+l,q*B+m,q*C+2*(l+m)) = _
    have k : q*(2*A+2*B-C) = 2*r.1+2*r.2.1-r.2.2 := div_mul_cancel₀ _ h.ne'
    simp only [l,m,Prod.ext_iff]
    exact ⟨by ring,by ring,by linarith⟩
  exact ⟨_,_,same 1,same (-1),equal_rows P z q l m,different P z q l m d,
    away P z q l m x y w⟩

end Distances.Sides.Turn

end
end

/-! # Exact order for each initial triangle -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Distances.Sides

open Turn (Rates rates Feasible)
open scoped Classical

variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {r : Rates} {n : ℕ}

lemma two (H : Arc M P V D f) (K : Arc M Q W F g) :
    Observations 2 f g ↔ rows P V = rows Q W := by
  have hf := dynamics H
  have hg := dynamics K
  rw [←show Three 2 (observed f) (observed g) ↔ Observations 2 f g from
    ⟨observe hf,convert_obs hf hg⟩,second hf hg,rows_iff,triple_inputs H,triple_inputs K]

theorem line (H : Arc M P V D f) (K : Arc M Q W F g) (hc : Collinear P) :
    Observations 2 f g ↔ Agree D F f g := by
  refine ⟨?_,fun h => h.tests H K 2⟩
  intro h
  have hr := (two H K).mp h
  exact (inputs H K).mp ⟨hr,.inl (flat_skew hc hr)⟩

lemma initial {T i j : ℝ} {u v : Trace} {x y z X Y Z : Row}
    (H : Law T i u x y z) (K : Law T j v X Y Z)
    (e : x.s 0 = X.s 0) (r : x.h 0 = X.h 0) : Same 1 x.s X.s :=
  ((Same.zero r).scale 2).rise e H.size K.size

/-- Equal entries of the triple of radial products. -/
def Level (r : Rates) : Prop := r.1 = r.2.1 ∧ r.2.1 = r.2.2

def order (P : Triple3) (r : Rates) : ℕ :=
  if Collinear P then 2 else if Equilateral P then if Level r then 5 else 4 else 3

lemma order_equilateral (hp : Sundman.ordinary P) (he : Equilateral P) :
    order P r = if Level r then 5 else 4 := by
  rw [order,ite_eq_right (not_flat hp he),ite_eq_left he]

theorem readings (H : Arc M P V D f) :
    rates P V = ((observed f).a.h 0,(observed f).b.h 0,(observed f).c.h 0) := by
  simp only [rates,observed,record,Edge.row,edge,H.position,H.velocity.deriv]

/-- The radial products used in the order test are directly observable.
Each is the initial length multiplied by its ordinary derivative. -/
theorem measured (H : Arc M P V D f) :
    rates P V =
      (‖a P‖ * deriv (fun t => ‖a (f t)‖) 0,
       ‖b P‖ * deriv (fun t => ‖b (f t)‖) 0,
       ‖c P‖ * deriv (fun t => ‖c (f t)‖) 0) := by
  have side {X : Edge} {T i : ℝ} {u : Trace} {Y Z : Row}
      (l : Law T i u X.row Y Z) (r : Same 1 X.row.s X.row.s) :
      X.row.h 0 = ‖X.q 0‖ * deriv (fun t => ‖X.q t‖) 0 := by
    have d := (sqrt_row l.pos r).left.diff.self_of_nhds.hasDerivAt
    have e := l.size.self_of_nhds.unique (d.pow 2)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at e
    exact mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0) (by rw [e,mul_assoc])
  have k := dynamics H
  have z := (k.regular 1).1.sizes
  rw [readings H,←H.position]
  exact congrArg₂ Prod.mk (side k.first z.a)
    (congrArg₂ Prod.mk (side k.second z.b) (side k.third z.c))

lemma level_iff (H : Arc M P V D f) : Level (rates P V) ↔ EqualRates f := by
  have hf := dynamics H
  change _ ↔ deriv (observed f).a.s 0 = deriv (observed f).b.s 0 ∧
    deriv (observed f).b.s 0 = deriv (observed f).c.s 0
  rw [readings H,hf.first.size.eq.eq_of_nhds,hf.second.size.eq.eq_of_nhds,
    hf.third.size.eq.eq_of_nhds]
  simp [Level]

lemma same_first (H : Arc M P V D f) (K : Arc M P W F g)
    (hr : rates P V = rates P W) : Observations 1 f g := by
  rw [readings H,readings K,Prod.mk.injEq,Prod.mk.injEq] at hr
  have p := dynamics H
  have q := dynamics K
  have e : (observed f).a.s 0 = (observed g).a.s 0 ∧
      (observed f).b.s 0 = (observed g).b.s 0 ∧ (observed f).c.s 0 = (observed g).c.s 0 := by
    simp only [observed,record,Edge.row,edge,H.position,K.position,and_self]
  exact observe p ⟨initial p.first q.first e.1 hr.1,initial p.second q.second e.2.1 hr.2.1,
    initial p.third q.third e.2.2 hr.2.2⟩

lemma equal_initial (H : Arc M P V D f) (he : Equilateral P) :
    EqualLengths 0 (observed f) := by
  rw [← H.position] at he
  exact ⟨.zero he.1,.zero he.2⟩

lemma equal_through_one (H : Arc M P V D f) (he : Equilateral P) (hl : Level (rates P V)) :
    EqualLengths 1 (observed f) := by
  rw [readings H] at hl
  have e := equal_initial H he
  have p := dynamics H
  exact ⟨initial p.first p.second e.ab.value hl.1,initial p.second p.third e.bc.value hl.2⟩

/-- A full answer for every pair of solutions. The position and the
velocity of the second solution need not be known. -/
theorem enough (H : Arc M P V D f) (K : Arc M Q W F g) :
    Observations (order P (rates P V)) f g ↔ Agree D F f g := by
  unfold order
  split_ifs with h e r
  · exact line H K h
  · exact five H K
  · exact four H K (mt (level_iff H).mpr r)
  · exact three H K e

/-- The only competitor positions used in the sharpness proof are P itself. -/
lemma until_last (hn : ¬Collinear P) (H : Arc M P V D f) (K : Arc M P W F g)
    (hr : rows P V = rows P W) :
    Observations (order P (rates P V)-1) f g := by
  have more (j : ℕ) (e : EqualLengths j (observed f)) : Observations (j+3) f g := by
    have hf := dynamics H
    apply observe hf
    exact (compare_orders hf (dynamics K)).mpr
      ⟨rows_iff.mpr (by rw [triple_inputs H,triple_inputs K,hr]),.inr e⟩
  rw [order,ite_eq_right hn]
  split_ifs with he hl
  · exact more 1 (equal_through_one H he hl)
  · exact more 0 (equal_initial H he)
  · exact (two H K).mpr hr

end Distances.Sides
end
end

/-! # Sharpness for prescribed positions and rates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Distances.Sides
open Turn (Rates rates Feasible)

/-- Only the first solution must start at the prescribed data.
The competing triangle can be arbitrary. -/
def Determines (M : Masses) (P : Triple3) (r : Rates) (n : ℕ) :=
  ∀ ⦃V Q W D F f g⦄, Arc M P V D f → Arc M Q W F g →
    rates P V = r → Observations n f g → Agree D F f g

variable (M : Masses) {P : Triple3} (hp : Sundman.ordinary P) {r : Rates}
include hp

/-- Two solutions with identical starting positions and the specified rates
agree through the preceding order, yet have different distance histories. -/
theorem rivals (hr : Feasible P r) :
    ∃ V W D F f g, Arc M P V D f ∧ Arc M P W F g ∧
      rates P V = r ∧ rates P W = r ∧
      Observations (order P r - 1) f g ∧ ¬ Agree D F f g := by
  by_cases hc : Collinear P
  · obtain ⟨V,W,v,w,d⟩ := Turn.along_line hp hc hr
    obtain ⟨D,f,H⟩ := Arc.start M P V hp
    obtain ⟨F,g,K⟩ := Arc.start M P W hp
    refine ⟨V,W,D,F,f,g,H,K,v,w,?_,fun e => d ((inputs H K).mpr e).1⟩
    rw [order,ite_eq_left hc]
    exact same_first H K (v.trans w.symm)
  obtain ⟨V,W,v,w,d,j,u⟩ := Turn.alternatives hp hc r
  obtain ⟨D,f,H⟩ := Arc.start M P V hp
  obtain ⟨F,g,K⟩ := Arc.start M P W hp
  refine ⟨V,W,D,F,f,g,H,K,v,w,?_,?_⟩
  · rw [←v]
    exact until_last hc H K d
  exact fun e => ((inputs H K).mpr e).2.elim j u

theorem possible : (∃ V D f, Arc M P V D f ∧ rates P V = r) ↔ Feasible P r := by
  constructor
  · rintro ⟨V,_,_,_,rfl⟩
    exact Turn.necessary P V
  intro hr
  obtain ⟨V,_,D,_,f,_,H,_,v,_⟩ := rivals M hp hr
  exact ⟨V,D,f,H,v⟩

/-- The least derivative order, uniform over the remaining velocity components. -/
theorem minimum (hr : Feasible P r) :
    IsLeast {n | Determines M P r n} (order P r) := by
  constructor
  · intro V Q W D F f g H K h
    rw [←h]
    exact (enough H K).mp
  intro n (hn : Determines M P r n)
  obtain ⟨_,_,_,_,_,_,H,K,v,_,eq,miss⟩ := rivals M hp hr
  by_contra! e
  exact miss (hn H K v fun i hi => eq i (by omega))

end Distances.Sides
end
end
