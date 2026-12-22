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
# Distances of a labelled Newtonian triple

`ThreeBody.Space.Sides.five` compares two maximal solutions at fixed masses
and gravity. The three distances and their first five derivatives at an
ordinary instant determine the maximal interval and the three distance
functions on it. See `Sides.three` and `Sides.four` for the lower orders,
`Sides.Example.separate` for the obstruction at four and
`Congruence.resolution` for recovery of the motion up to a change of frame.

The proof first determines a Gram matrix up to a single mixed product.
If the product differs, all three sides have the same squared length,
radial product and squared relative speed. In that case the Newton field
preserves a linear constraint on the two triangles taken together.

The exceptional companion is constructed explicitly. General existence
from arbitrary ordinary initial conditions is a separate theorem.
-/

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

end ThreeBody

namespace ThreeBody.Space

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma dot3 (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp
  ring

lemma norm3 (x : E) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [← real_inner_self_eq_norm_sq,dot3]
  ring

abbrev Triple3 := Bodies E

def diag (x : E) : Triple3 := (x,x,x)

def shiftBy (x : E) (q : Triple3) := q + diag x

lemma mass_center (M : Masses) (q : Bodies E) :
    M.total • M.center q = M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2 := by
  rw [Masses.center,smul_inv_smul₀ M.total_pos.ne']

lemma center_sub_diag (M : Masses) (q : Bodies E) (x : E) :
    M.center (q - (x,x,x)) = M.center q - x := by
  apply (smul_right_injective E M.total_pos.ne')
  dsimp only
  rw [mass_center,smul_sub,mass_center]
  simp only [Prod.fst_sub,Prod.snd_sub,Masses.total]
  module

lemma shift_center (M : Masses) (x : E) (q : Triple3) :
    M.center (shiftBy x q) = M.center q + x := by
  have h := center_sub_diag M (shiftBy x q) x
  rw [show shiftBy x q - (x,x,x) = q by exact add_sub_cancel_right q (diag x)] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

lemma shift_ordinary (x : E) (q : Triple3) :
    Sundman.ordinary (shiftBy x q) ↔ Sundman.ordinary q := by
  simp only [Sundman.ordinary,leftGap,rightGap,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    add_sub_add_right_eq_sub]

lemma shift_accel (M : Masses) (x : E) (q : Triple3) :
    M.accel (shiftBy x q) = M.accel q := by
  simp only [Masses.accel,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

lemma shift_spread (M : Masses) (x : E) (q : Triple3) :
    M.spread (shiftBy x q) = M.spread q := by
  simp only [Masses.spread,Masses.relative,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    add_sub_add_right_eq_sub]

lemma shift_energy (M : Masses) (x y : E) (q v : Triple3) :
    M.energyOf (shiftBy x q) (shiftBy y v) = M.energyOf q v := by
  simp only [Masses.energyOf,Masses.binding,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    add_sub_add_right_eq_sub,Masses.spread,Masses.relative]

lemma line_deriv (a b : E) (t : ℝ) :
    HasDerivAt (fun u => diag (a + u • b)) (diag b) t := by
  have h := ((hasDerivAt_id' t).smul_const b).const_add a
  rw [one_smul] at h
  exact h.prodMk (h.prodMk h)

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

/-! # Finite comparisons of derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides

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

end ThreeBody.Space.Sides

end
end

/-! # The scalar equations and the first nonzero side difference -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides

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

/-- A criterion for agreement through the fourth derivative but not the fifth. -/
theorem sharp (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (he : EqualLengths 1 p) (hv : p.a.v 0 ≠ p.b.v 0)
    (hd : p.d 0 ≠ q.d 0) : Three 4 p q ∧ ¬ Three 5 p q := by
  have hh := rows_step P Q (rows_step P Q h (he.lower (Nat.zero_le _))) he
  refine ⟨extend P Q hh,?_⟩
  intro h₅
  have hm : EqualLengths 2 p := hidden P Q h₅ hd
  exact hv (equal_pair P.first P.second P.third.pos hm.ab hm.bc hm.ca).v.value

end ThreeBody.Space.Sides

namespace ThreeBody.Space.Sides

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

end ThreeBody.Space.Sides

end
end

/-! # The measured derivatives in Newtonian motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Signal

open ThreeBody.Release
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

lemma by_body {w : Triple3} (h : HasDerivAt f w t) :
    HasDerivAt (fun u => (f u).1) w.1 t ∧
    HasDerivAt (fun u => (f u).2.1) w.2.1 t ∧
    HasDerivAt (fun u => (f u).2.2) w.2.2 t := by
  have hh := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hh,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hh⟩

lemma regular_near (h : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    ∀ᶠ u in 𝓝 t, Sundman.ordinary (f u) :=
  Sundman.ordinary_near h.cont ho

end ThreeBody.Space.Signal

namespace ThreeBody.Space.Sides

open ThreeBody.Release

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

end ThreeBody.Space.Sides

namespace ThreeBody.Space.Sides

open ThreeBody.Release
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

lemma vector_motion (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    {u v w : Triple3 → E} (h : Cycle (edge u f) (edge v f) (edge w f))
    (hl : LinearEdge u) (hu : u P ≠ 0) (hi : 0 < i)
    (he : ∀ Q, u (M.accel Q) = (-(total M-i)) • pull (u Q) + i • (pull (v Q)+pull (w Q))) :
    Moves (total M) i (edge u f) (edge v f) (edge w f) := by
  have hh := H.flight
  have hs := Signal.regular_near (hh.laws _ hh.origin) (by rw [H.position];exact ho)
  refine ⟨hi,by simpa only [edge,H.position] using hu,?_,?_⟩
  · filter_upwards [hs,hh.isOpen.mem_nhds hh.origin] with t ht hm
    exact hl ((hh.laws _ hm).regular ht).2.1.hasDerivAt
  filter_upwards [hs,hh.isOpen.mem_nhds hh.origin] with t ht hm
  have hw := hl ((hh.laws _ hm).regular ht).2.2
  rw [he] at hw
  rw [h.vec_formula]
  exact hw

theorem dynamics (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    Dynamics (total M) (oppositeA M) (oppositeB M) (oppositeC M) (observed f) := by
  obtain ⟨ha,hb,hc⟩ := (ordinary_edges _).mp ho
  have ht := triangle f
  exact projection ht
    (vector_motion H ho ht linearA ha (mul_pos M.grav M.h₃) (accelA M))
    (vector_motion H ho ht.rotate linearB hb (mul_pos M.grav M.h₁) (accelB M))
    (vector_motion H ho ht.rotate.rotate linearC hc (mul_pos M.grav M.h₂) (accelC M))

end ThreeBody.Space.Sides

end
end

/-! # The nine scalar data and the one remaining sign -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides

open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}
variable {p q : Shape} {x y : Row}

/-- The pairwise distances in the order AB, BC, CA, at every physical time. -/
def History (D F : Set ℝ) (f g : ℝ → Triple3) :=
  D = F ∧ ∀ t ∈ D, distances (f t) = distances (g t)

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

lemma size_from_lengths (M : Masses) (e : distances P = distances Q) :
    M.spread P = M.spread Q := by
  simp only [distances,Prod.mk.injEq] at e
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,
    norm_sub_rev P.2.2 P.1,norm_sub_rev Q.2.2 Q.1,e.1,e.2.1,e.2.2]

theorem History.tests (h : History D F f g) (H : MaximalFlight M P V D f)
    (n : ℕ) : Observations n f g := by
  have hm := H.flight.isOpen.mem_nhds H.flight.origin
  have hh (u : ℝ × ℝ × ℝ → ℝ) :
      (fun t => u (distances (f t))) =ᶠ[𝓝 (0:ℝ)] fun t => u (distances (g t)) :=
    eventually_of_mem hm fun t ht => congrArg u (h.2 t ht)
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

lemma triple_inputs (H : MaximalFlight M P V D f) : triple (observed f) = rows P V := by
  simp only [triple,observed,snapshot,record,Edge.row,edge,H.position,H.velocity.deriv,
    rows,data,real_inner_self_eq_norm_sq]

lemma skew_inputs (H : MaximalFlight M P V D f) : (observed f).d 0 = skew P V := by
  simp only [observed,record,Edge.skew,edge,H.position,H.velocity.deriv,skew]

lemma uniform_inputs (H : MaximalFlight M P V D f) : EqualRows (observed f) ↔ Uniform P V := by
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

end ThreeBody.Space.Sides

end
end

/-! # Orthogonal maps and common drift -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Tidal.Ejection.Frame

open ThreeBody.Release
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
variable (F : E →ₗᵢ[ℝ] E)

def send (P : Triple3) : Triple3 := (F P.1,F P.2.1,F P.2.2)

lemma center (M : Masses) (P : Triple3) : M.center (send F P) = F (M.center P) := by
  simp only [Masses.center,send,map_smul,map_add]

lemma energy (M : Masses) (P Z : Triple3) :
    M.energyOf (send F P) (send F Z) = M.energyOf P Z := by
  simp only [Masses.energyOf,Masses.binding,Masses.spread,Masses.relative,
    send,←map_sub,F.norm_map,F.inner_map_map]

lemma spread (M : Masses) (P : Triple3) : M.spread (send F P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,send,←map_sub,F.inner_map_map]

lemma accel (M : Masses) (P : Triple3) :
    M.accel (send F P) = send F (M.accel P) := by
  have hx (x : E) : pull (F x) = F (pull x) := by rw [pull,F.norm_map,pull,map_smul]
  simp only [Masses.accel,send,←map_sub,hx]
  simp only [map_smul,map_add,map_sub,map_neg]

lemma ordinary (P : Triple3) : Sundman.ordinary (send F P) ↔ Sundman.ordinary P := by
  simp only [ordinary_edges,send,←map_sub,map_ne_zero_iff F F.injective]

lemma one_rate {g : ℝ → E} (h : HasDerivAt g x t) :
    HasDerivAt (fun s => F (g s)) (F x) t :=
  F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma three_rate (h : HasDerivAt f P t) :
    HasDerivAt (fun s => send F (f s)) (send F P) t :=
  (one_rate F h.fst).prodMk ((one_rate F h.snd.fst).prodMk (one_rate F h.snd.snd))

lemma crossing {g k : ℝ → E} (h : Crossing g k t) :
    Crossing (fun s => F (g s)) (fun s => F (k s)) t := by
  obtain ⟨hv,a,ha,hl⟩ := h
  refine ⟨(one_rate F hv.hasDerivAt).differentiableAt,F a,by rw [F.norm_map,ha],?_⟩
  simpa only [Function.comp_def,unitEdge,F.norm_map,map_smul] using
    (F.continuous.tendsto a).comp hl

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (send F (f t))) :
    M.energyOf (send F (f t)) (deriv (fun s => send F (f s)) t) = e ∧
    DifferentiableAt ℝ (fun s => send F (f s)) t ∧
    HasDerivAt (deriv (fun s => send F (f s))) (M.accel (send F (f t))) t := by
  have hj := (ordinary F _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := three_rate F hd.hasDerivAt
  refine ⟨by rw [hh.deriv,energy,he],hh.differentiableAt,?_⟩
  rw [accel]
  apply (three_rate F ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (three_rate F (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight M e D (fun u => send F (f u)) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [spread];exact hx.apart,?_,?_,regular F A ht,?_,?_,?_⟩
  · exact ((F.continuous.continuousAt.comp hx.cont.fst).prodMk_nhds
      ((F.continuous.continuousAt.comp hx.cont.snd.fst).prodMk_nhds
        (F.continuous.continuousAt.comp hx.cont.snd.snd)))
  · simp only [center]
    exact (one_rate F hx.center.hasDerivAt).differentiableAt
  · intro he
    simpa only [send,map_sub] using crossing F (hx.first (F.injective he))
  · intro he
    simpa only [send,map_sub] using crossing F (hx.second (F.injective he))
  intro he
  simpa only [send,map_sub] using crossing F (hx.last (F.injective he))

end ThreeBody.Space.Tidal.Ejection.Frame

namespace ThreeBody.Space.Congruence

open ThreeBody.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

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

def move (x y : E) (f : ℝ → Triple3) (t : ℝ) := shiftBy (x + t • y) (f t)

lemma moved_deriv (x y : E) (h : HasDerivAt f V t) :
    HasDerivAt (move x y f) (shiftBy y V) t :=
  h.add (line_deriv x y t)

lemma regular (x y : E) (A : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (move x y f t)) :
    M.energyOf (move x y f t) (deriv (move x y f) t) = e ∧
    DifferentiableAt ℝ (move x y f) t ∧
    HasDerivAt (deriv (move x y f)) (M.accel (move x y f t)) t := by
  have hj := (shift_ordinary _ _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := moved_deriv x y hd.hasDerivAt
  refine ⟨by rw [hh.deriv,move,shift_energy,he],hh.differentiableAt,?_⟩
  rw [show M.accel (move x y f t) = M.accel (f t) from shift_accel _ _ _]
  apply (ha.add_const (diag y)).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (moved_deriv x y (hu.regular hv).2.1.hasDerivAt).deriv

lemma moved_contact (x y : E) {edge z : ℝ → E} (h : Crossing edge z t) :
    Crossing edge (fun s => z s + (x + s • y)) t :=
  ⟨h.1.add (line_deriv x y t).differentiableAt.fst,h.2⟩

/-- A Galilean shift preserves the physical laws even at a binary collision. -/
theorem flight (x y : E) (A : Flight M e D f) : Flight M e D (move x y f) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [move,shift_spread];exact hx.apart,?_,?_,regular x y A ht,?_,?_,?_⟩
  · exact hx.cont.add (line_deriv x y t).continuousAt
  · simp only [move,shift_center]
    exact hx.center.add (line_deriv x y t).differentiableAt.fst
  all_goals
    simp only [move,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_left_inj,
      add_sub_add_right_eq_sub]
    intro he
  · exact moved_contact x y (hx.first he)
  · exact moved_contact x y (hx.second he)
  exact moved_contact x y (hx.last he)

/-- One orthogonal map and two common shifts, for positions and velocities. -/
def Equivalent (P V Q W : Triple3) :=
  ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W

lemma a_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    a (shiftBy x (send R.toLinearIsometry P)) = R (a P) := by
  simp [a,shiftBy,diag,send]

lemma b_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    b (shiftBy x (send R.toLinearIsometry P)) = R (b P) := by
  simp [b,shiftBy,diag,send]

lemma c_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    c (shiftBy x (send R.toLinearIsometry P)) = R (c P) := by
  simp [c,shiftBy,diag,send]

lemma translated (R : E ≃ₗᵢ[ℝ] E) (P Q : Triple3)
    (hu : R (a P) = a Q) (hv : R (b P) = b Q) :
    ∃ x, shiftBy x (send R.toLinearIsometry P) = Q := by
  let x := Q.1 - R P.1
  refine ⟨x,?_⟩
  let S := shiftBy x (send R.toLinearIsometry P)
  have ha : S.1 = Q.1 := by simp [S,x,shiftBy,diag,send]
  have hb : S.2.1 = Q.2.1 := by
    have e := (a_shift R P x).trans hu
    change S.2.1 - S.1 = Q.2.1 - Q.1 at e
    rw [ha] at e
    simpa using e
  have hc : S.2.2 = Q.2.2 := by
    have e := (b_shift R P x).trans hv
    change S.2.2 - S.2.1 = Q.2.2 - Q.2.1 at e
    rw [hb] at e
    simpa using e
  exact Prod.ext ha (Prod.ext hb hc)

theorem criterion : Equivalent P V Q W ↔ rows P V = rows Q W ∧ skew P V = skew Q W := by
  constructor
  · rintro ⟨R,x,y,rfl,rfl⟩
    simp only [rows,data,skew,a_shift,b_shift,c_shift,LinearIsometryEquiv.inner_map_map]
    trivial
  rintro ⟨h,hd⟩
  obtain ⟨R,hr⟩ := alignment _ _ (gram h hd)
  obtain ⟨x,hx⟩ := translated R P Q (hr 0) (hr 1)
  obtain ⟨y,hy⟩ := translated R V W (hr 2) (hr 3)
  exact ⟨R,x,y,hx,hy⟩

end ThreeBody.Space.Congruence
namespace ThreeBody.Space.Congruence

open ThreeBody.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

/-- One change of inertial frame carries both the initial data and the entire
maximal motion, including values at every binary collision. -/
def Together (P V Q W : Triple3) (D F : Set ℝ) (f g : ℝ → Triple3) :=
  D = F ∧ ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W ∧
    ∀ t ∈ D, shiftBy (x + t • y) (send R.toLinearIsometry (f t)) = g t

/-! ## Congruent launches determine a single change of frame on the full domain -/

lemma embed_motion (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : Equivalent P V Q W) :
    D ⊆ F ∧ ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W ∧
    ∀ t ∈ D, shiftBy (x + t • y) (send R.toLinearIsometry (f t)) = g t := by
  obtain ⟨R,x,y,hx,hy⟩ := he
  have hf := flight x y (Tidal.Ejection.Frame.flight R.toLinearIsometry H.flight)
  have hv := moved_deriv x y (Tidal.Ejection.Frame.three_rate R.toLinearIsometry H.velocity)
  rw [hy] at hv
  obtain ⟨hd,eq⟩ := K.longest _ _ _ hf (by simp only [move,H.position,zero_smul,add_zero,hx]) hv
  exact ⟨hd,R,x,y,hx,hy,fun _ ht => (eq ht).symm⟩

lemma transport (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : Equivalent P V Q W) : Together P V Q W D F f g := by
  obtain ⟨hr,hd⟩ := criterion.mp he
  have hp := embed_motion H K he
  have hq := embed_motion K H (criterion.mpr ⟨hr.symm,hd.symm⟩)
  exact ⟨Subset.antisymm hp.1 hq.1,hp.2⟩

lemma together_iff (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Together P V Q W D F f g ↔ Equivalent P V Q W := by
  -- Retain the original named arguments for callers of this equivalence.
  have _ := And.intro ho hp
  refine ⟨?_,transport H K⟩
  rintro ⟨_,R,x,y,hx,hy,_⟩
  exact ⟨R,x,y,hx,hy⟩

end ThreeBody.Space.Congruence

end
end

/-! # Determining the lifetime by continuity at a total collision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Newton

open ThreeBody.Release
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

open ThreeBody.Release

def inertiaAt (M : Masses) (f : ℝ → Triple3) (t : ℝ) := M.spread (f t)

end ThreeBody.Space.Tidal.LongRange

namespace ThreeBody.Space.Signal

open ThreeBody.Release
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

/-! # Local invariance under a tangent vector field -/
public section
noncomputable section
open Set Filter
open scoped Topology

namespace ThreeBody.Space.Sides.Direct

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

end ThreeBody.Space.Sides.Direct

end
end

/-! # The linear space traced by a pair of equilateral solutions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Direct
open ThreeBody.Release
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

lemma ordinary (hs : 0 < M.spread P) (h : distances P = (r,r,r)) :
    Sundman.ordinary P := by
  simp only [distances,Prod.mk.injEq] at h
  have hr : 0 < r := by
    refine lt_of_le_of_ne (h.1 ▸ norm_nonneg (P.2.1-P.1)) ?_
    intro hz
    simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,
      norm_sub_rev P.2.2 P.1,h.1,h.2.1,h.2.2,← hz] at hs
    norm_num at hs
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  simpa only [leftGap,rightGap,norm_sub_rev P.2.2 P.1,h.1,h.2.1,h.2.2] using
    (show 0 < r ∧ 0 < r ∧ 0 < r from ⟨hr,hr,hr⟩)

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

end ThreeBody.Space.Sides.Direct

end
end

/-! # Propagation on the common time interval -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace ThreeBody.Space.Sides.Direct
open ThreeBody.Release
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ}

def field (M : Masses) (z : Pair × Pair) : Pair × Pair :=
  (z.2,M.accel z.1.1,M.accel z.1.2)

def path (f g : ℝ → Triple3) (s : ℝ) : Pair × Pair :=
  ((f s,g s),deriv f s,deriv g s)

/-- While both motions exist, membership is locally constant. At a possible
boundary point only the positions are known to be continuous. Membership of
the positions excludes a binary and restores continuity of the velocities. -/
lemma locally {L : Submodule ℝ Pair} {e k : ℝ} (H : Flight M e D f) (K : Flight M k F g)
    (safe : ∀ u ∈ D ∩ F, (f u,g u) ∈ L →
      Sundman.ordinary (f u) ∧ Sundman.ordinary (g u))
    (maps : ∀ {z : Pair}, z ∈ L → (M.accel z.1,M.accel z.2) ∈ L) (ht : t ∈ D ∩ F) :
    ∀ᶠ s in 𝓝 t, path f g t ∈ L.prod L ↔ path f g s ∈ L.prod L := by
  have A := H.laws _ ht.1
  have B := K.laws _ ht.2
  by_cases hp : (f t,g t) ∈ L
  · obtain ⟨oa,ob⟩ := safe t ht hp
    have sol : ∀ᶠ s in 𝓝 t, HasDerivAt (path f g) (field M (path f g s)) s := by
      filter_upwards [H.isOpen.mem_nhds ht.1,K.isOpen.mem_nhds ht.2,
        Sundman.ordinary_near A.cont oa,Sundman.ordinary_near B.cont ob] with s hs ht oa' ob'
      obtain ⟨_,df,ddf⟩ := (H.laws _ hs).regular oa'
      obtain ⟨_,dg,ddg⟩ := (K.laws _ ht).regular ob'
      exact (df.hasDerivAt.prodMk dg.hasDerivAt).prodMk (ddf.prodMk ddg)
    by_cases hv : path f g t ∈ L.prod L
    · have sm : ContDiffAt ℝ 1 (field M) (path f g t) :=
        contDiffAt_snd.prodMk (((accel_regular M oa).comp (f := fun z : Pair × Pair => z.1.1) (path f g t) contDiffAt_fst.fst).prodMk
          ((accel_regular M ob).comp (f := fun z : Pair × Pair => z.1.2) (path f g t) contDiffAt_fst.snd))
      have h := tangent (S := L.prod L) (fun z hz => ⟨hz.2,maps hz.1⟩) sm sol hv
      exact h.mono fun _ hs => iff_of_true hv hs
    · have h := sol.self_of_nhds.continuousAt.preimage_mem_nhds
        ((L.prod L).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hv)
      exact Filter.eventually_of_mem h fun _ hs => iff_of_false hv hs
  · have h : ∀ᶠ s in 𝓝 t, (f s,g s) ∉ L := A.cont.prodMk_nhds B.cont
      (L.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hp)
    exact h.mono fun _ hs =>
      iff_of_false (fun h' => hp h'.1) (fun h' => hs h'.1)

lemma preserve {L : Submodule ℝ Pair} {e k : ℝ} (H : Flight M e D f) (K : Flight M k F g)
    (safe : ∀ u ∈ D ∩ F, (f u,g u) ∈ L →
      Sundman.ordinary (f u) ∧ Sundman.ordinary (g u))
    (maps : ∀ {z : Pair}, z ∈ L → (M.accel z.1,M.accel z.2) ∈ L)
    (h0 : path f g 0 ∈ L.prod L) (ht : t ∈ D ∩ F) : path f g t ∈ L.prod L := by
  have hc := (H.interval.ordConnected.inter K.interval.ordConnected).isPreconnected
  let inL (u : ℝ) := path f g u ∈ L.prod L
  have hh := hc.induction₂ (fun s u => inL s ↔ inL u)
    (fun _ hs => (locally H K safe maps hs).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (show 0 ∈ D ∩ F from ⟨H.origin,K.origin⟩) ht
  exact hh.mp h0

lemma initial (P V Q W : Triple3) :
    (P,Q) ∈ space P V Q W ∧ (V,W) ∈ space P V Q W := by
  unfold space
  rw [Submodule.mem_comap,Submodule.mem_comap]
  exact ⟨Submodule.subset_span (by left; rfl),Submodule.subset_span (by right; rfl)⟩

lemma span_path (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hu : Uniform P V) (he : rows P V = rows Q W) (ht : t ∈ D ∩ F) :
    path f g t ∈ (space P V Q W).prod (space P V Q W) := by
  refine preserve H.flight K.flight ?_ (stable M hu he) ?_ ht
  · intro s hs hp
    obtain ⟨r,ha,hb⟩ := common (z := (f s,g s)) hu he hp
    exact ⟨ordinary (H.flight.laws _ hs.1).apart ha,ordinary (K.flight.laws _ hs.2).apart hb⟩
  change (f 0,g 0) ∈ _ ∧ (deriv f 0,deriv g 0) ∈ _
  rw [H.position,K.position,H.velocity.deriv,K.velocity.deriv]
  exact initial P V Q W

lemma equilateral (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hu : Uniform P V) (he : rows P V = rows Q W) (ht : t ∈ D ∩ F) :
    ∃ r, distances (f t) = (r,r,r) ∧ distances (g t) = (r,r,r) := by
  exact common (z := (f t,g t)) hu he (span_path H K hu he ht).1

end ThreeBody.Space.Sides.Direct

end
end

/-! # Identification by the three distance jets, without a global time change -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace ThreeBody.Space.Sides.Direct
open ThreeBody.Release
open Congruence
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}

lemma rigid (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : Equivalent P V Q W) {t : ℝ} (ht : t ∈ D) :
    distances (f t) = distances (g t) := by
  obtain ⟨_,R,x,y,_,_,eq⟩ := transport H K he
  change (‖a (f t)‖,‖b (f t)‖,‖c (f t)‖) = (‖a (g t)‖,‖b (g t)‖,‖c (g t)‖)
  simp only [← eq t ht,a_shift,b_shift,c_shift,LinearIsometryEquiv.norm_map]

lemma realize (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hm : Match P V Q W) : History D F f g := by
  have same {t} (ht : t ∈ D ∩ F) : distances (f t) = distances (g t) := by
    rcases hm with ⟨hr,hd|hu⟩
    · exact rigid H K (criterion.mpr ⟨hr,hd⟩) ht.1
    obtain ⟨_,ha,hb⟩ := equilateral H K hu hr ht
    exact ha.trans hb.symm
  have hd := Signal.same_interval H K (fun _ ht => size_from_lengths M (same ht))
  exact ⟨hd,fun _ ht => same ⟨ht,hd ▸ ht⟩⟩

lemma launch (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ Match P V Q W := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  rw [←show Three 5 (observed f) (observed g) ↔ Observations 5 f g from
    ⟨observe hf,convert_obs hf hg⟩,compare_all hf hg,rows_iff,triple_inputs H,triple_inputs K,
    skew_inputs H,skew_inputs K,uniform_inputs H,Match]

end ThreeBody.Space.Sides.Direct

namespace ThreeBody.Space.Sides
open Direct
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}

theorem five (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ History D F f g :=
  ⟨fun h => realize H K ((launch H K ho hp).mp h),fun h => h.tests H 5⟩

theorem inputs (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Match P V Q W ↔ History D F f g :=
  ⟨realize H K,fun h => (launch H K ho hp).mp (h.tests H 5)⟩

theorem uniform_iff (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    Uniform P V ↔ ∀ t ∈ D, Equilateral (f t) := by
  constructor
  · intro hu t ht
    obtain ⟨r,hr,_⟩ := equilateral H H hu rfl (show t ∈ D ∩ D from ⟨ht,ht⟩)
    simp only [distances,Prod.mk.injEq] at hr
    simp only [Equilateral,hr.1,hr.2.1,hr.2.2,and_self]
  intro he
  have hf := dynamics H ho
  have h₁ : (observed f).a.s =ᶠ[𝓝 (0:ℝ)] (observed f).b.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).1
  have h₂ : (observed f).b.s =ᶠ[𝓝 (0:ℝ)] (observed f).c.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).2
  have h := (hf.regular 2).1.sizes
  exact (uniform_inputs H).mp ((second_inside hf).mp ⟨h.a.congr .rfl h₁,h.b.congr .rfl h₂⟩)

variable (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
  (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
include H K ho hp

theorem earlier (hne : ¬ EqualLengths n (observed f)) :
    Observations (n+3) f g ↔ History D F f g := by
  refine ⟨?_,fun h => h.tests H (n+3)⟩
  intro h
  have hf := dynamics H ho
  have hg := dynamics K hp
  obtain ⟨hr,hs⟩ := (compare_orders hf hg).mp (convert_obs hf hg h)
  rw [rows_iff,triple_inputs H,triple_inputs K] at hr
  rw [skew_inputs H,skew_inputs K] at hs
  exact realize H K ⟨hr,Or.inl (hs.resolve_right hne)⟩

theorem three (hne : ¬Equilateral P) : Observations 3 f g ↔ History D F f g := by
  apply earlier (n := 0) H K ho hp
  intro h
  apply hne
  rw [← H.position]
  exact ⟨h.ab.value,h.bc.value⟩

theorem four (hne : ¬EqualRates f) : Observations 4 f g ↔ History D F f g := by
  apply earlier (n := 1) H K ho hp
  intro h
  apply hne
  have ha := h.ab.jets 1 le_rfl
  have hb := h.bc.jets 1 le_rfl
  rw [iteratedDeriv_one,iteratedDeriv_one] at ha hb
  exact ⟨ha,hb⟩

end ThreeBody.Space.Sides

end
end

/-! # Order four fails for a pair of prescribed launches -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Example

open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}
variable {p q : Shape} {d e : ℝ}

def points : Triple3 := (!₂[1,0,0],!₂[0,1,0],!₂[0,0,1])

def plus : Triple3 := (!₂[1,2,0],!₂[-1,0,1],!₂[1,-1,0])

def minus : Triple3 := (!₂[1,0,2],!₂[1,0,-1],!₂[-1,1,0])

lemma ordinary : Sundman.ordinary points := by
  apply (ordinary_edges _).mpr
  have aux {x : E} (h : ‖x‖^2 = 2) : x ≠ 0 := by
    intro e
    norm_num [e] at h
  refine ⟨aux ?_,aux ?_,aux ?_⟩ <;>
    norm_num [points,norm3]

structure Measured (p : Shape) (d : ℝ) : Prop where
  sa : p.a.s 0 = 2
  sb : p.b.s 0 = 2
  sc : p.c.s 0 = 2
  ha : p.a.h 0 = 0
  hb : p.b.h 0 = 0
  hc : p.c.h 0 = 0
  va : p.a.v 0 = 9
  vb : p.b.v 0 = 6
  vc : p.c.v 0 = 9
  skew : p.d 0 = d

lemma forward (H : MaximalFlight M points plus D f) : Measured (observed f) (-6) := by
  constructor <;>
    simp only [observed,record,Edge.row,Edge.skew,edge,H.position,H.velocity.deriv] <;>
    norm_num [points,plus,a,b,c,norm3,dot3]

lemma reverse (H : MaximalFlight M points minus D f) : Measured (observed f) 6 := by
  constructor <;>
    simp only [observed,record,Edge.row,Edge.skew,edge,H.position,H.velocity.deriv] <;>
    norm_num [points,minus,a,b,c,norm3,dot3]

lemma Measured.match_rows (h : Measured p d) (u : Measured q e) : Rows 0 p q :=
  ⟨⟨.zero (h.sa.trans u.sa.symm),.zero (h.ha.trans u.ha.symm),.zero (h.va.trans u.va.symm)⟩,
   ⟨.zero (h.sb.trans u.sb.symm),.zero (h.hb.trans u.hb.symm),.zero (h.vb.trans u.vb.symm)⟩,
   ⟨.zero (h.sc.trans u.sc.symm),.zero (h.hc.trans u.hc.symm),.zero (h.vc.trans u.vc.symm)⟩⟩

lemma Measured.level (h : Measured p d) (u : Dynamics T i j k p) : EqualLengths 1 p :=
  ⟨((Same.zero (h.ha.trans h.hb.symm)).scale 2).rise (h.sa.trans h.sb.symm)
      u.first.size u.second.size,
    ((Same.zero (h.hb.trans h.hc.symm)).scale 2).rise (h.sb.trans h.sc.symm)
      u.second.size u.third.size⟩

theorem separate (H : MaximalFlight M points plus D f) (K : MaximalFlight M points minus F g) :
    Observations 4 f g ∧ ¬Observations 5 f g ∧ ¬History D F f g := by
  have hf := dynamics H ordinary
  have hg := dynamics K ordinary
  have h := forward H
  have l := reverse K
  obtain ⟨hs,hu⟩ := sharp hf hg (h.match_rows l) (h.level hf)
    (by rw [h.va,h.vb]; norm_num) (by rw [h.skew,l.skew]; norm_num)
  have hn : ¬Observations 5 f g := fun he => hu (convert_obs hf hg he)
  exact ⟨observe hf hs,hn,fun ht => hn (ht.tests H 5)⟩

end ThreeBody.Space.Sides.Example

end
end

/-! # Four vectors in three dimensions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Congruence

open ThreeBody.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

abbrev Weights := Fin 4 → ℝ

def mix (P V : Triple3) (l : Weights) : E := ∑ i, l i • vectors P V i

/-- Every four vectors in physical space satisfy a nontrivial real relation. -/
lemma relation (P V : Triple3) : ∃ l : Weights, mix P V l = 0 ∧ ∃ i, l i ≠ 0 := by
  have hh : ¬ LinearIndependent ℝ (vectors P V) := by
    intro hi
    have := hi.fintype_card_le_finrank
    change Fintype.card (Fin 4) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) at this
    simp at this
  rw [Fintype.linearIndependent_iff] at hh
  push Not at hh
  exact hh

def coefficient (l : Weights) (j : Fin 4) := ∑ i, l i * entry i j 1

lemma factor (i j : Fin 4) (t : ℝ) : entry i j t = entry i j 1 * t := by
  unfold entry
  split_ifs <;> ring

lemma one_difference (h : rows P V = rows Q W) (l : Weights) (j : Fin 4) :
    ⟪mix P V l,vectors P V j⟫ - ⟪mix Q W l,vectors Q W j⟫ =
      coefficient l j * half P V Q W := by
  simp only [mix,sum_inner,real_inner_smul_left,← Finset.sum_sub_distrib,← mul_sub,
    difference h,coefficient,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [factor i j (half P V Q W),mul_assoc]

def slope (l : Weights) := ∑ j, l j * coefficient l j

theorem square_difference (h : rows P V = rows Q W) (l : Weights) :
    ‖mix P V l‖^2 - ‖mix Q W l‖^2 = slope l * half P V Q W := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  conv_lhs =>
    congr
    · rhs; unfold mix
    · rhs; unfold mix
  simp only [inner_sum,real_inner_smul_right,← Finset.sum_sub_distrib,← mul_sub,
    one_difference h,slope,Finset.sum_mul,mul_assoc]

/-- The coefficient matrix of the free scalar is invertible. -/
lemma trivial (l : Weights) (h : ∀ j, coefficient l j = 0) : ∀ i, l i = 0 := by
  have hc := And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (h 3)))
  simp [coefficient,entry] at hc
  intro i
  fin_cases i <;> simp_all

theorem unique_relation (h : rows P V = rows Q W) (hd : skew P V ≠ skew Q W)
    (l : Weights) (hp : mix P V l = 0) (hq : mix Q W l = 0) : ∀ i, l i = 0 := by
  apply trivial
  intro j
  have h0 : half P V Q W ≠ 0 := div_ne_zero (sub_ne_zero.mpr hd) (by norm_num)
  have he := one_difference h l j
  rw [hp,hq,inner_zero_left,inner_zero_left,sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_right h0

variable {S Z : Triple3}

/-- A strict intermediate value of the free scalar would require four
linearly independent vectors. This is where dimension three enters. -/
theorem no_middle (h : rows P V = rows Q W) (k : rows Q W = rows S Z)
    (h₁ : skew P V < skew Q W) (h₂ : skew Q W < skew S Z) : False := by
  obtain ⟨l,hq,i,hi⟩ := relation Q W
  have hleft := square_difference h l
  have hright := square_difference k l
  rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hleft
  rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub] at hright
  have hn : half P V Q W < 0 := by unfold half; linarith
  have hm : half Q W S Z < 0 := by unfold half; linarith
  have hz : slope l = 0 := by
    rcases lt_trichotomy (slope l) 0 with hn'|he|hp'
    · have ht := mul_pos_of_neg_of_neg hn' hm
      linarith only [ht,hright,sq_nonneg ‖mix S Z l‖]
    · exact he
    have ht := mul_neg_of_pos_of_neg hp' hn
    linarith only [ht,hleft,sq_nonneg ‖mix P V l‖]
  rw [hz,zero_mul,sq_eq_zero_iff,norm_eq_zero] at hleft
  exact hi (unique_relation h h₁.ne l hleft hq i)

/-- Among three spatial realizations of the same nine scalars, two have
identical Gram matrices. No independence or triangle inequalities are needed. -/
theorem two (h : rows P V = rows Q W) (k : rows Q W = rows S Z) :
    skew P V = skew Q W ∨ skew Q W = skew S Z ∨ skew P V = skew S Z := by
  have hk := h.trans k
  by_contra! hn
  obtain ⟨hu,hv,hw⟩ := hn
  rcases hu.lt_or_gt with ha|hb <;> rcases hv.lt_or_gt with hc|hd
  · exact no_middle h k ha hc
  · rcases hw.lt_or_gt with he|hf
    · exact no_middle hk k.symm he hd
    exact no_middle hk.symm h hf ha
  · rcases hw.lt_or_gt with he|hf
    · exact no_middle h.symm hk hb he
    exact no_middle k hk.symm hc hf
  exact no_middle k.symm h.symm hd hb

end ThreeBody.Space.Congruence

end
end

/-! # All changes of frame and the exceptional sign -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Congruence

open ThreeBody.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

lemma observations_iff (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 2 f g ↔ rows P V = rows Q W := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  rw [←show Three 2 (observed f) (observed g) ↔ Observations 2 f g from
    ⟨observe hf,convert_obs hf hg⟩,second hf hg,rows_iff,triple_inputs H,triple_inputs K]

/-- For a record that ever ceases to be equilateral there is no ambiguity
in the entire motion apart from a single change of frame. -/
theorem classify (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    History D F f g ↔ Together P V Q W D F f g ∨
      (Observations 2 f g ∧ ∀ t ∈ D, Equilateral (f t)) := by
  rw [←inputs H K ho hp,together_iff H K ho hp,criterion,
    observations_iff H K ho hp,←uniform_iff H ho,Sides.Match,and_or_left]

theorem fifth (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (hne : ∃ t ∈ D, ¬Equilateral (f t)) :
    Observations 5 f g ↔ Together P V Q W D F f g := by
  rw [five H K ho hp,classify H K ho hp]
  obtain ⟨s,hs,hn⟩ := hne
  exact or_iff_left (fun h => hn (h.2 s hs))

/-- Two derivatives already leave at most two distinct spatial motions,
modulo a single change of inertial frame on each motion. -/
theorem at_most_two {S Z : Triple3} {L : Set ℝ} {k : ℝ → Triple3}
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (J : MaximalFlight M S Z L k)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (hj : Sundman.ordinary S)
    (h : Observations 2 f g) (u : Observations 2 g k) :
    Together P V Q W D F f g ∨ Together Q W S Z F L g k ∨ Together P V S Z D L f k := by
  rw [together_iff H K ho hp,together_iff K J hp hj,together_iff H J ho hj,
      criterion,criterion,criterion]
  have hr := (observations_iff H K ho hp).mp h
  have hs := (observations_iff K J hp hj).mp u
  rcases two hr hs with ha|ha|ha
  · exact Or.inl ⟨hr,ha⟩
  · exact Or.inr (Or.inl ⟨hs,ha⟩)
  exact Or.inr (Or.inr ⟨hr.trans hs,ha⟩)

/-! ## Opposite signs of the angular datum -/

/-- Reflect the relative velocities about the common radial expansion.
The factor may have either sign. -/
def flipped (P V : Triple3) :=
  (2 * ⟪a P,a V⟫ / ⟪a P,a P⟫) • P - V

lemma edge_a (t : ℝ) : a (t • P - V) = t • a P - a V := by
  change t • P.2.1 - V.2.1 - (t • P.1 - V.1) = t • (P.2.1-P.1) - (V.2.1-V.1)
  rw [smul_sub]
  abel

lemma edge_b (t : ℝ) : b (t • P - V) = t • b P - b V := by
  change t • P.2.2 - V.2.2 - (t • P.2.1 - V.2.1) = t • (P.2.2-P.2.1) - (V.2.2-V.2.1)
  rw [smul_sub]
  abel

lemma edge_c (t : ℝ) : c (t • P - V) = t • c P - c V := by
  change t • P.1 - V.1 - (t • P.2.2 - V.2.2) = t • (P.1-P.2.2) - (V.1-V.2.2)
  rw [smul_sub]
  abel

theorem skew_flipped (P V : Triple3) : skew P (flipped P V) = -skew P V := by
  rw [skew,skew,flipped,edge_a,edge_b,inner_sub_right,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma same_data (h : t * ⟪x,x⟫ = 2 * ⟪x,v⟫) :
    data x (t • x - v) = data x v := by
  have hm : ⟪x,t • x - v⟫ = ⟪x,v⟫ := by
    rw [inner_sub_right,real_inner_smul_right,h]
    ring
  refine Prod.ext rfl (Prod.ext hm ?_)
  change ⟪t • x - v,t • x - v⟫ = ⟪v,v⟫
  rw [inner_sub_left,real_inner_smul_left,hm,inner_sub_right,
    real_inner_smul_right,real_inner_comm x v]
  ring

theorem rows_flipped (ho : Sundman.ordinary P) (hu : Uniform P V) :
    rows P (flipped P V) = rows P V := by
  have ha : a P ≠ 0 := ((ordinary_edges P).mp ho).1
  have hn : ⟪a P,a P⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq];positivity
  have hh := div_mul_cancel₀ (2*⟪a P,a V⟫) hn
  simp only [Uniform,rows,data,Prod.mk.injEq] at hu
  rw [rows,flipped,edge_a,edge_b,edge_c]
  refine Prod.ext (same_data hh) (Prod.ext (same_data ?_) (same_data ?_))
  · rw [←hu.1.1,←hu.1.2.1]
    exact hh
  rw [←hu.2.1,←hu.2.2.1,←hu.1.1,←hu.1.2.1]
  exact hh

/-- On a permanently equilateral record the only possible ambiguity in
initial data is this explicit sign change. -/
theorem alternatives (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (hu : Uniform P V) (hr : rows P V = rows Q W) :
    Equivalent P V Q W ∨ Equivalent P (flipped P V) Q W := by
  by_cases he : skew P V = skew Q W
  · exact Or.inl (criterion.mpr ⟨hr,he⟩)
  have hf := rows_flipped ho hu
  refine Or.inr (criterion.mpr ⟨hf.trans hr,?_⟩)
  have hv : Uniform Q W := by unfold Uniform at *;rwa [←hr]
  have hg := rows_flipped hp hv
  have hz : skew P V ≠ 0 := by
    intro hn
    have hq : skew Q W ≠ 0 := fun e => he (hn.trans e.symm)
    have hj := two hr hg.symm
    rw [skew_flipped,hn] at hj
    rcases hj with h|h|h <;> exact hq (by linarith)
  have hj := two hf hr
  rw [skew_flipped] at hj ⊢
  exact (hj.resolve_left (fun h => hz (by linarith))).resolve_left he

/-- The unmeasured orientation is the only exception to identification. -/
theorem resolution (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ Together P V Q W D F f g ∨
      ((∀ t ∈ D, Equilateral (f t)) ∧ Equivalent P (flipped P V) Q W) := by
  rw [five H K ho hp,←inputs H K ho hp,together_iff H K ho hp,←uniform_iff H ho]
  constructor
  · rintro ⟨hr,hd|hu⟩
    · exact Or.inl (criterion.mpr ⟨hr,hd⟩)
    exact (alternatives ho hp hu hr).imp_right (And.intro hu)
  rintro (h|⟨hu,h⟩)
  · obtain ⟨hr,hd⟩ := criterion.mp h
    exact ⟨hr,Or.inl hd⟩
  exact ⟨(rows_flipped ho hu).symm.trans (criterion.mp h).1,Or.inr hu⟩

namespace Twin
open Sides.Direct

/-! ## Reflecting one uniform solution

The alternating product extracts the coefficient of the initial velocity
in any linear combination of the two initial edge triples. Changing just
that coefficient's vector realizes the other sign of the mixed product. -/

def centre (M : Masses) : Triple3 →ₗ[ℝ] E where
  toFun := M.center
  map_add' X Y := by
    simp only [Masses.center,Prod.fst_add,Prod.snd_add]
    module
  map_smul' r X := by
    simp only [Masses.center,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    module

lemma centre_diag (M : Masses) (x : E) : centre M (diag x) = x := by
  have h : centre M (diag x - diag x) = centre M (diag x) - x :=
    center_sub_diag M (diag x) x
  rw [sub_self,map_zero] at h
  exact sub_eq_zero.mp h.symm

lemma edges_diag (x : E) : edges (diag x) = 0 := by simp [edges,a,b,c,diag]

lemma identify (M : Masses) (he : edges P = edges Q) (hc : centre M P = centre M Q) :
    P = Q := by
  have hd : P - Q = diag ((P - Q).1) := by
    have h : edges (P-Q) = 0 := by rw [map_sub,he,sub_self]
    change (a (P-Q),b (P-Q),c (P-Q)) = (0,0,0) at h
    simp only [Prod.mk.injEq,a,b,sub_eq_zero] at h
    exact Prod.ext rfl (Prod.ext h.1 (h.2.1.trans h.1))
  have h0 : centre M (P-Q) = 0 := by rw [map_sub,hc,sub_self]
  rw [hd,centre_diag] at h0
  exact sub_eq_zero.mp (hd.trans (by rw [h0]; rfl))

lemma force (M : Masses) {r : ℝ} (h : distances P = (r,r,r)) :
    M.accel P = (-total M * (r^3)⁻¹) • (P - diag (centre M P)) := by
  apply identify M
  · rw [acceleration M h,map_smul,map_sub,edges_diag,sub_zero]
  rw [map_smul,map_sub,centre_diag,sub_self,smul_zero]
  change M.center (M.accel P) = 0
  unfold Masses.center Masses.accel
  module

def alternating (P : Triple3) : Triple3 →ₗ[ℝ] ℝ where
  toFun X := ⟪a P,X.2.1⟫ - ⟪X.1,b P⟫
  map_add' X Y := by
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left,inner_add_right]
    ring
  map_smul' r X := by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul,
      real_inner_smul_left,real_inner_smul_right]
    ring

def coefficient (P V : Triple3) : Triple3 →ₗ[ℝ] ℝ :=
  (skew P V)⁻¹ • (alternating P).comp edges

lemma extract {i j : ℝ} (hs : skew P V ≠ 0) (he : i • edges P + j • edges V = edges Q) :
    coefficient P V Q = j := by
  change (skew P V)⁻¹ * alternating P (edges Q) = j
  rw [← he,map_add,map_smul,map_smul]
  change (skew P V)⁻¹ * (i * skew P P + j * skew P V) = j
  rw [show skew P P = 0 by unfold skew; exact sub_self _,mul_zero,zero_add]
  field_simp

/-- Remove the centre component of the velocity correction. The missing
constant velocity is restored by a Galilean change of frame at the end. -/
def shear (M : Masses) (P V W : Triple3) : Triple3 →ₗ[ℝ] Triple3 :=
  LinearMap.id + (coefficient P V).smulRight (W-V-diag (centre M (W-V)))

lemma shear_apply (M : Masses) (P V W X : Triple3) :
    shear M P V W X = X + coefficient P V X • (W-V-diag (centre M (W-V))) := rfl

lemma centre_shear (M : Masses) (P V W X : Triple3) :
    centre M (shear M P V W X) = centre M X := by
  rw [shear_apply,map_add,map_smul,map_sub,centre_diag,sub_self,smul_zero,add_zero]

lemma shear_diag (M : Masses) (P V W : Triple3) (x : E) :
    shear M P V W (diag x) = diag x := by
  simp [shear_apply,coefficient,edges_diag]

lemma image (M : Masses) (hu : Uniform P V) (hs : skew P V ≠ 0)
    (hr : rows P V = rows P W) (h : (Q,Q) ∈ space P V P V) :
    ∃ r, distances Q = (r,r,r) ∧ distances (shear M P V W Q) = (r,r,r) := by
  obtain ⟨i,j,he⟩ := Submodule.mem_span_pair.mp (show (edges Q,edges Q) ∈
    Submodule.span ℝ ({(edges P,edges P),(edges V,edges V)} : Set Pair) from h)
  have hx : i • edges P + j • edges V = edges Q := congrArg Prod.fst he
  apply common (z := (Q,shear M P V W Q)) hu hr
  refine Submodule.mem_span_pair.mpr ⟨i,j,Prod.ext hx ?_⟩
  change i • edges P + j • edges W = edges (shear M P V W Q)
  rw [shear_apply,map_add,map_smul,extract hs hx,map_sub,edges_diag,sub_zero,map_sub,← hx]
  module

lemma commute (M : Masses) {r : ℝ} (h : distances Q = (r,r,r))
    (k : distances (shear M P V W Q) = (r,r,r)) :
    M.accel (shear M P V W Q) = shear M P V W (M.accel Q) := by
  rw [force M k,force M h,map_smul,map_sub,shear_diag,centre_shear]

lemma same_energy (M : Masses) {R : Triple3} (h : distances P = distances Q)
    (k : distances V = distances R) : M.energyOf P V = M.energyOf Q R := by
  rw [Masses.energyOf,Masses.energyOf,size_from_lengths M k]
  simp only [distances,Prod.mk.injEq] at h
  simp only [Masses.binding,norm_sub_rev P.2.2 P.1,norm_sub_rev Q.2.2 Q.1,h.1,h.2.1,h.2.2]

lemma derivative (A : Triple3 →ₗ[ℝ] Triple3) (h : HasDerivAt f V t) :
    HasDerivAt (fun s => A (f s)) (A V) t :=
  A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma transformed (H : MaximalFlight M P V D f) (hu : Uniform P V)
    (hs : skew P V ≠ 0) (hr : rows P V = rows P W) :
    let A := shear M P V W
    Flight M (M.energyOf P V) D (fun t => A (f t)) ∧
    ∀ t ∈ D, distances (f t) = distances (A (f t)) ∧ Sundman.ordinary (A (f t)) := by
  let A := shear M P V W
  have h (t : ℝ) (ht : t ∈ D) := span_path H H hu rfl (t := t) ⟨ht,ht⟩
  have ho (t : ℝ) (ht : t ∈ D) : Sundman.ordinary (f t) := by
    obtain ⟨r,ha,_⟩ := image (Q := f t) M hu hs hr (h t ht).1
    exact Direct.ordinary (H.flight.laws t ht).apart ha
  have lens (t : ℝ) (ht : t ∈ D) :
      distances (f t) = distances (A (f t)) ∧ Sundman.ordinary (A (f t)) := by
    obtain ⟨r,ha,hb⟩ := image (Q := f t) M hu hs hr (h t ht).1
    have eq := ha.trans hb.symm
    exact ⟨eq,Direct.ordinary (by rw [← size_from_lengths M eq];exact (H.flight.laws t ht).apart) hb⟩
  refine ⟨⟨H.flight.isOpen,H.flight.interval,H.flight.origin,?_⟩,lens⟩
  intro t ht
  obtain ⟨e1,o1⟩ := lens t ht
  obtain ⟨r,ha,hb⟩ := image (Q := f t) M hu hs hr (h t ht).1
  obtain ⟨s,va,vb⟩ := image (Q := deriv f t) M hu hs hr (h t ht).2
  have atT := H.flight.laws t ht
  obtain ⟨energy,hv,ha'⟩ := atT.regular (ho t ht)
  have hd := derivative A hv.hasDerivAt
  have ne := (ordinary_edges _).mp o1
  refine ⟨by rw [← size_from_lengths M e1]; exact atT.apart,hd.continuousAt,?_,?_,
    fun eq => (ne.1 (sub_eq_zero.mpr eq.symm)).elim,
    fun eq => (ne.2.1 (sub_eq_zero.mpr eq.symm)).elim,
    fun eq => (ne.2.2 (sub_eq_zero.mpr eq.symm)).elim⟩
  · change DifferentiableAt ℝ (fun s => centre M (shear M P V W (f s))) t
    simp only [centre_shear]
    exact atT.center
  intro _
  refine ⟨?_,hd.differentiableAt,?_⟩
  · rw [hd.deriv,← same_energy M e1 (va.trans vb.symm)]
    exact energy
  rw [commute M ha hb]
  apply (derivative A ha').congr_of_eventuallyEq
  filter_upwards [H.flight.isOpen.mem_nhds ht] with u hu'
  exact (derivative A ((H.flight.laws u hu').regular (ho u hu')).2.1.hasDerivAt).deriv

/-- On a common interval, two solutions with equal initial data coincide
if just the first one is known to have no collisions. -/
lemma coincide {k : ℝ} (A : Flight M e D f) (B : Flight M k F g)
    (ho : ∀ t ∈ D, Sundman.ordinary (f t))
    (hp : f 0 = g 0) (hv : deriv f 0 = deriv g 0) : EqOn f g (D ∩ F) := by
  let L := LinearMap.ker (LinearMap.fst ℝ Triple3 Triple3 - LinearMap.snd ℝ Triple3 Triple3)
  have mem (z : Pair) : z ∈ L ↔ z.1 = z.2 := by
    simp only [L,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.fst_apply,
      LinearMap.snd_apply,sub_eq_zero]
  have safe : ∀ u ∈ D ∩ F, (f u,g u) ∈ L →
      Sundman.ordinary (f u) ∧ Sundman.ordinary (g u) := by
    intro u hu hh
    have eq : f u = g u := (mem _).mp hh
    exact ⟨ho u hu.1,eq ▸ ho u hu.1⟩
  have maps {z : Pair} (h : z ∈ L) : (M.accel z.1,M.accel z.2) ∈ L :=
    (mem _).mpr (congrArg M.accel ((mem _).mp h))
  intro t ht
  have h0 : path f g 0 ∈ L.prod L := ⟨(mem _).mpr hp,(mem _).mpr hv⟩
  exact (mem _).mp (preserve A B safe maps h0 ht).1

/-- The mixed product is the signed angular momentum measured on two
successive edges, up to half the inertia. Only the lengths and radial products enter. -/
lemma component (M : Masses) (hu : Uniform P V) :
    2*M.angular P V (a P) (b P) = -M.spread P * skew P V := by
  have third (X : Triple3) : X.2.2-X.1 = a X+b X := by unfold a b; abel
  have sum (X : Triple3) : c X = -(a X + b X) := by unfold c a b; abel
  simp only [Uniform,rows,data,Prod.mk.injEq,sum,inner_neg_left,inner_neg_right,
    inner_add_left,inner_add_right,real_inner_comm (a P) (b P),
    real_inner_comm (a V) (b P)] at hu
  have angle : ⟪a P,b P⟫ = -⟪a P,a P⟫/2 := by linarith only [hu.2.1]
  have mixed : ⟪a P,b V⟫ = -⟪a P,a V⟫-⟪a V,b P⟫ := by linarith only [hu.2.2.1]
  have left (X : Triple3) : X.2.1-X.1 = a X := rfl
  have right (X : Triple3) : X.2.2-X.2.1 = b X := rfl
  simp only [Masses.angular,Masses.spread,Masses.relative,components,Real.inner_apply,skew,
    ←inner_sub_left,third,left,right,inner_add_left,inner_add_right,
    real_inner_comm (a P) (b P),real_inner_comm (a P) (a V),real_inner_comm (b P) (b V),
    real_inner_comm (a P) (b V),←hu.1.1,←hu.1.2.1,angle,mixed]
  ring

lemma all_time (H : MaximalFlight M P V D f) (hu : Uniform P V)
    (hs : skew P V ≠ 0) : D = univ := by
  have hp := (H.flight.laws _ H.flight.origin).apart
  rw [H.position] at hp
  apply H.all (a P) (b P)
  intro hz
  have h := component M hu
  rw [hz,mul_zero] at h
  exact mul_ne_zero (neg_ne_zero.mpr hp.ne') hs h.symm

lemma shear_position (M : Masses) (P V W : Triple3) : shear M P V W P = P := by
  have hz : coefficient P V P = 0 := by
    change (skew P V)⁻¹ * skew P P = 0
    simp [skew]
  rw [shear_apply,hz,zero_smul,add_zero]

lemma shear_velocity (M : Masses) (W : Triple3) (hs : skew P V ≠ 0) :
    shiftBy (centre M (W-V)) (shear M P V W V) = W := by
  have h1 : coefficient P V V = 1 := by
    change (skew P V)⁻¹ * skew P V = 1
    exact inv_mul_cancel₀ hs
  rw [shiftBy,shear_apply,h1,one_smul]
  abel

theorem construct (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    (hu : Uniform P V) (hs : skew P V ≠ 0) :
    ∃ g, MaximalFlight M P (flipped P V) D g ∧ History D D f g := by
  have full := all_time H hu hs
  let W := flipped P V
  let A := shear M P V W
  let y := centre M (W-V)
  let g := move 0 y (fun s => A (f s))
  obtain ⟨k,he⟩ := transformed H hu hs (rows_flipped ho hu).symm
  have B : Flight M (M.energyOf P V) D g := flight 0 y k
  have hp : g 0 = P := by simp [g,move,H.position,A,shear_position,shiftBy,diag]
  have hv : HasDerivAt g W 0 := by
    have h := moved_deriv 0 y (derivative A H.velocity)
    rw [shear_velocity M W hs] at h
    exact h
  have hord (s : ℝ) (hh : s ∈ D) : Sundman.ordinary (g s) :=
    (shift_ordinary _ _).mpr (he s hh).2
  have hist (s : ℝ) (hh : s ∈ D) : distances (f s) = distances (g s) := by
    rw [(he s hh).1]
    simp only [g,move,A,W,distances,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]
  have en := ((B.laws _ B.origin).regular (hp.symm ▸ ho)).1
  rw [hp,hv.deriv] at en
  rw [← en] at B
  refine ⟨g,⟨B,hp,hv,?_,?_,?_,?_⟩,rfl,hist⟩
  · intro a ha b hb
    apply Set.finite_empty.subset
    exact fun t ht => (ht.2 (hord t (B.interval.ordConnected.out ha hb ht.1))).elim
  · rw [Arrival,full]
    exact ⟨fun h => (not_bddAbove_univ h).elim,fun h => (not_bddBelow_univ h).elim⟩
  · exact fun _ _ _ => full
  intro k F z K hp' hv'
  have eq := coincide B K hord (hp.trans hp'.symm) (hv.deriv.trans hv'.deriv.symm)
  rw [full,univ_inter] at eq
  exact ⟨by rw [full]; exact subset_univ _,eq⟩

end Twin

/-- This is an actual second solution whenever the skew is nonzero, for
every mass list, with exactly the original maximal time interval. -/
theorem partner (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    (hu : Uniform P V) (hs : skew P V ≠ 0) :
    ∃ g, MaximalFlight M P (flipped P V) D g ∧ History D D f g ∧
      ¬Together P V P (flipped P V) D D f g := by
  obtain ⟨g,K,hh⟩ := Twin.construct H ho hu hs
  refine ⟨g,K,hh,?_⟩
  intro h
  have he := (criterion.mp ((together_iff H K ho ho).mp h)).2
  rw [skew_flipped] at he
  exact hs (by linarith)

/-- Necessary and sufficient condition on the input, free of trajectories. -/
theorem ambiguous_iff (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    (∃ Q W F g, MaximalFlight M Q W F g ∧ Sundman.ordinary Q ∧
      History D F f g ∧ ¬Together P V Q W D F f g) ↔ Uniform P V ∧ skew P V ≠ 0 := by
  constructor
  · rintro ⟨Q,W,F,g,K,hp,hh,ht⟩
    obtain ⟨hr,hk⟩ := (inputs H K ho hp).mpr hh
    have he : ¬Equivalent P V Q W := mt (together_iff H K ho hp).mpr ht
    have hn := fun h => he (criterion.mpr ⟨hr,h⟩)
    have hu := hk.resolve_left hn
    have hd := ((criterion.mp ((alternatives ho hp hu hr).resolve_left he))).2
    rw [skew_flipped] at hd
    exact ⟨hu,fun hz => hn (by linarith)⟩
  rintro ⟨hu,hs⟩
  obtain ⟨g,K,hh,ht⟩ := partner H ho hu hs
  exact ⟨P,flipped P V,D,g,K,ho,hh,ht⟩

end ThreeBody.Space.Congruence

end
end
