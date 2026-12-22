module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-!
# Distances and inertia of a Newtonian triple

For a given maximal motion in physical time, compare two measurements.
1. The three labelled lengths, at fixed masses and gravity. The sharp
   uniform order is five at a regular launch. See Sides.five and
   Congruence.ambiguous_iff for the exceptional second motion.
2. The scalar barycentric inertia, allowing different masses and gravity.
   Agreement on an accumulating set determines the function, the lifetime
   and the contact dates. See Signal.Common.of_samples and Signal.finite_common.

Both use the same definition of motion, including the matching condition
at binary encounters. Neither assumes a formula for an orbit between
observations. General existence is a separate assertion.

The last section checks the change of variables independently for a
forced pair in any real inner product space.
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

/-- Newtonian acceleration of each labeled body. The formula applies at
ordinary times, when all three distances are positive. -/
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

/-! # Projecting the velocity on the three bodies -/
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

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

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

/-! # Inertia through binary collisions

For an existing Newtonian flight, the observables are functions of physical time.
At a binary with separation r and relative velocity v put H = ⟪x,v⟫.
The two limits H²/r and H³/(t−a) give the two-thirds law directly.

To compare two inertias I use a common parameter s = I'/2 + C t. Its inverse
is a component of a polynomial system, including at a collision. A Noetherian
argument and Rolle's theorem suffice for unique continuation.

The spatial statements are in ThreeBody.Space.
* Flight.impact₂ and Flight.cusp₂ give the separation and both cusps.
* Signal.complete_record identifies the full scalar functions and lifetimes.
* Signal.finite_common includes the contact dates at a uniform finite order.

The proof assumes existing motions and gives no numerical value for the order.
-/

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

/-! ## From a cluster of zeros to equality near the point -/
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

/-! ## Finitely many observables closed under differentiation -/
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

/-! ## Using the same clock for both records -/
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

/-! ## Polynomial right hand sides -/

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

/-! ## A finite set of generators -/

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

/-! ## The reparameterized system -/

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

/-! ## The observable gap and both cusps in the original frame -/
namespace ThreeBody.Space
open Real Tidal.Ejection
variable {M : Masses} {t a b c e : ℝ} {D : Set ℝ} {f : ℝ → Triple3}
  {h v w : ℝ → E}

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

/-! ## The 26 scalar generators for the enlarged Newtonian phase space -/
namespace ThreeBody.Space.Signal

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

/-! ## Arithmetic and Euclidean operations inside the algebra -/
namespace ThreeBody.Space.Signal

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

/-! ## Mass, distance and coordinate generators -/
namespace ThreeBody.Space.Signal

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

/-! ## The observable and all accelerations belong to the algebra -/
namespace ThreeBody.Space.Signal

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

/-! ## Ordinary derivative rules for the three coordinates and inverse distances -/
namespace ThreeBody.Space.Signal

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

end ThreeBody.Space.Signal

/-! ## Closure under time differentiation reduces to the generator rules -/
namespace ThreeBody.Space.Signal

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

/-! ## The ordinary Newtonian equations preserve the algebra -/
namespace ThreeBody.Space.Signal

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

/-! ## Every ordinary derivative of the scalar record is a polynomial observable -/
namespace ThreeBody.Space.Signal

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

/-! ## A uniform ordinary comparison

The sequence belongs to one fixed algebra of functions on pairs of ordinary
states. Its value and the comparison order are independent of any choice
of analytic continuation. -/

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
