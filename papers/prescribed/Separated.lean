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
# Three measurements in Newtonian motion

The positions are in Euclidean space. Masses and the gravitational
constant are positive. Binary encounters are included in maximal motions.

1. At the first alignment of a triangle dropped from rest, does the
   original longest side stay longest? See Release.keeps_longest_iff
   and Release.open_upsets. This question is planar.
2. How many derivatives of three labelled lengths fix their entire
   histories in space? See Sides.five, Congruence.ambiguous_iff and
   Sides.enough for the sharper bound at prescribed initial rates.
3. How much is determined by inertia alone, even at a collision?
   See Signal.Common.of_samples and Signal.every_date.

All three arguments use the same Newton field. For sharpness in part III
we construct entire motions directly. Even if all three distances grow at
least linearly in both time directions, one derivative less does not
suffice. See Sides.Scatter.separated for the precise bound.

Only the final-motion clause in part IV cites an additional theorem,
Inertia.Classifies. It is an explicit premise of the corollaries that
use it. No classification theorem is needed for equal lifetimes, complete
inertia histories or contact dates.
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

/-! # I. The first alignment of a triangle released from rest -/

/-! # One energy calculation for a release from rest

Distances, forces and conserved quantities are expressed in the three
particle positions and velocities. The strict Gram inequality defines a
triangle in any real inner product space.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Variational
def independent (x y : E) := 0 < ‖x‖^2*‖y‖^2-⟪x,y⟫^2

end Variational
open Variational (independent)

def triangle (Q : Bodies E) := independent (leftGap Q) (rightGap Q)

namespace Masses
variable (M : Masses)

/-- Twice the kinetic energy in the release frame. -/
def kinetic (V : Bodies E) := M.m₁*‖V.1‖^2 + M.m₂*‖V.2.1‖^2 + M.m₃*‖V.2.2‖^2

end Masses

namespace Uniform
def d12 (Q : Bodies E) := ‖Q.2.1-Q.1‖^2
def d23 (Q : Bodies E) := ‖Q.2.2-Q.2.1‖^2
def d13 (Q : Bodies E) := ‖Q.2.2-Q.1‖^2
end Uniform

namespace Sundman
variable {Q : Bodies E}

-- A triangle has no coincident vertices, irrespective of mass.
lemma ordinary_triangle (_M : Masses) (h : triangle Q) : ordinary Q := by
  unfold triangle Variational.independent at h
  refine ⟨norm_pos_iff.mpr ?_,norm_pos_iff.mpr ?_,norm_pos_iff.mpr ?_⟩
  · intro hz
    simp [hz] at h
  · intro hz
    simp [hz] at h
  · intro hz
    rw [eq_neg_of_add_eq_zero_left hz, norm_neg, inner_neg_left,
      real_inner_self_eq_norm_sq, neg_sq, ← sq, sub_self] at h
    exact (lt_irrefl _ h)

omit [InnerProductSpace ℝ E] in
lemma lengths (h : ordinary Q) :
    0 < ‖Q.2.1-Q.1‖ ∧ 0 < ‖Q.2.2-Q.2.1‖ ∧ 0 < ‖Q.2.2-Q.1‖ := by
  have ht := h.2.2
  rw [gap_sum] at ht
  exact ⟨h.1,h.2.1,ht⟩

omit [InnerProductSpace ℝ E] in
lemma binding_pos (M : Masses) (h : ordinary Q) : 0 < M.binding Q := by
  obtain ⟨ha,hb,hc⟩ := lengths h
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  unfold Masses.binding
  positivity

end Sundman

namespace Release
/-- The endpoints lie in an ordinary Newtonian motion. All three
velocities are zero at time zero. -/
structure Drop (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  rank : ∀ t ∈ Icc 0 T, triangle (q t)
  speed : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Icc 0 T, HasDerivAt v (M.accel (q t)) t

end Release

variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E}

namespace Masses
lemma edge_diff {x : ℝ → E} {y : E} (hx : HasDerivAt x y t) (hp : 0 < ‖x t‖) (k : ℝ) :
    HasDerivAt (fun s => k / ‖x s‖) (-k*⟪y,pull (x t)⟫) t := by
  have hn : HasDerivAt (fun s => ‖x s‖) (2*⟪x t,y⟫/(2*‖x t‖)) t := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hx.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  convert! (hasDerivAt_const t k).div hn hp.ne' using 1
  rw [pull,real_inner_smul_right,real_inner_comm y]
  field_simp
  ring

/-- Each pair contributes one derivative of a reciprocal distance.
The work done by the corresponding two forces cancels it. -/
lemma rest_work (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (M.accel (q t)) t)
    (ho : Sundman.ordinary (q t)) :
    HasDerivAt (fun s => M.kinetic (v s) - 2*M.binding (q s)) 0 t := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths ho
  have a := edge_diff (HasDerivAt.sub hq.snd.fst hq.fst) ha (M.G*M.m₁*M.m₂)
  have b := edge_diff (HasDerivAt.sub hq.snd.snd hq.snd.fst) hb (M.G*M.m₂*M.m₃)
  have c := edge_diff (HasDerivAt.sub hq.snd.snd hq.fst) hc (M.G*M.m₁*M.m₃)
  have d := (show HasDerivAt (fun u => (v u).1) (M.accel (q t)).1 t from hv.fst)
  have e := (show HasDerivAt (fun u => (v u).2.1) (M.accel (q t)).2.1 t from hv.snd.fst)
  have f := (show HasDerivAt (fun u => (v u).2.2) (M.accel (q t)).2.2 t from hv.snd.snd)
  convert! (((d.norm_sq.const_mul M.m₁).add (e.norm_sq.const_mul M.m₂)).add
    (f.norm_sq.const_mul M.m₃)).sub (((a.add b).add c).const_mul 2) using 1
  simp only [accel,Pi.sub_apply,inner_sub_left,inner_sub_right,inner_add_right,inner_neg_right,
    real_inner_smul_right]
  ring

end Masses

theorem Release.Drop.energy_bound (H : Release.Drop M T q v) (ht : t ∈ Icc 0 T) :
    M.kinetic (v t) ≤ 2*M.binding (q t) := by
  have hd := fun u hu => Masses.rest_work (H.speed u hu) (H.newton u hu)
    (Sundman.ordinary_triangle M (H.rank u hu))
  have hx := constant_of_has_deriv_right_zero
    (f := fun u => M.kinetic (v u) - 2*M.binding (q u)) (a := 0) (b := T)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) t ht
  rw [H.rest,show M.kinetic (0 : Bodies E) = 0 by simp [Masses.kinetic]] at hx
  have hp := Sundman.binding_pos M (Sundman.ordinary_triangle M (H.rank 0 (left_mem_Icc.mpr H.time.le)))
  linarith only [hx,hp]

end ThreeBody

end
end

/-! # A first exit on a common time interval

At a regular point of the vector field, a family of nearby initial conditions
shares a short existence interval. To reach a first zero, it suffices to bound
the duration of every positive arc and to keep it in a compact regular set.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Release

theorem unique_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {f g : ℝ → X} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (F (g t)) t)
    (sf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (f t))
    (sg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (g t))
    (he : f a = g a) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  let S := f '' Icc a b ∪ g '' Icc a b
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have hl : LocallyLipschitzOn S F := by
    intro p hp
    have hh : ContDiffAt ℝ 1 F p := by
      rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact sf t ht
      exact sg t ht
    obtain ⟨K,U,hu,hK⟩ := hh.exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hK) cf (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    cg (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he

theorem flow_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t ∧
        ContinuousAt (fun u => z u t) y := by
  obtain ⟨ε,he,a,r,L,K,hr,h⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α,ha,hc⟩ := (h 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hh := closedBall_mem_nhds x (show (0:ℝ) < (r:ℝ) by exact_mod_cast hr)
  have ht : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  have hb := prod_mem_nhds hh (Icc_mem_nhds ht.1 ht.2)
  have htend : Tendsto α (𝓝 (x,0)) (𝓝 x) := by
    have hα : α (x,0) = x := (ha x (mem_of_mem_nhds hh)).1
    simpa only [ContinuousAt,hα] using (hc (x,0) (mem_of_mem_nhds hb)).continuousAt hb
  obtain ⟨U,hU,V,hV,huv⟩ := mem_nhds_prod_iff.mp (htend.eventually hp)
  obtain ⟨l,b,h₀,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (isOpen_Ioo.mem_nhds ht))
  refine ⟨b/2,half_pos h₀.2,fun y t => α (y,t),?_⟩
  have hb' := ball_mem_nhds x (show (0:ℝ) < (r:ℝ) by exact_mod_cast hr)
  filter_upwards [hU,hb'] with y hy hy'
  have hb'' := mem_of_superset (isOpen_ball.mem_nhds hy') ball_subset_closedBall
  have hy'' := mem_of_mem_nhds hb''
  refine ⟨(ha y hy'').1,?_⟩
  intro t ht'
  have hv := h₁ (show t ∈ Ioo l b from
    ⟨h₀.1.trans_le ht'.1,ht'.2.trans_lt (half_lt_self h₀.2)⟩)
  refine ⟨huv (show (y,t) ∈ U ×ˢ V from ⟨hy,hv.1⟩),
    ((ha y hy'').2 t (Ioo_subset_Icc_self hv.2)).hasDerivAt (Icc_mem_nhds hv.2.1 hv.2.2),?_⟩
  have hm := prod_mem_nhds hb'' (Icc_mem_nhds hv.2.1 hv.2.2)
  have hα := (hc (y,t) (mem_of_mem_nhds hm)).continuousAt hm
  exact ContinuousAt.comp (x := y) (f := fun u : E => (u,t)) hα
    (show ContinuousAt (fun u : E => (u,t)) y by fun_prop)

theorem flow_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ContinuousAt (fun y => z y T) x ∧
      ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t := by
  obtain ⟨T,hT,z,hz⟩ := flow_tube hf hp
  refine ⟨T,hT,z,(hz.self_of_nhds.2 T (right_mem_Icc.mpr hT.le)).2.2,?_⟩
  exact hz.mono fun y hy => ⟨hy.1,fun t ht => ⟨(hy.2 t ht).1,(hy.2 t ht).2.1⟩⟩

theorem flow_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∃ z : ℝ → E, z 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z t) ∧ HasDerivAt z (F (z t)) t := by
  obtain ⟨T,hT,f,_,h⟩ := flow_family hf hp
  exact ⟨T,hT,h.mono fun y hy => ⟨f y,hy⟩⟩

/-! ## Extension past an ordinary endpoint -/

section
theorem bounded_extension {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hk : IsCompact K) {P : ℝ → (ℝ → X) → Prop} {L : ℝ} {goal : Prop}
    (hi : ∃ r z, P r z)
    (hb : ∀ t z, P t z → t ≤ L ∧ z t ∈ K)
    (hl : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ t z, P t z → z t = y →
      goal ∨ ∃ w, P (t+d) w) : goal := by
  let S := {u : ℝ | ∃ z, P u z}
  have hs : S.Nonempty := hi
  have hh : BddAbove S := ⟨L,fun _ h => by obtain ⟨z,hz⟩ := h;exact (hb _ z hz).1⟩
  obtain ⟨t,_,ht,h⟩ := exists_seq_tendsto_sSup hs hh
  choose z hz using (show ∀ n, ∃ z, P (t n) z from h)
  obtain ⟨x,hx,φ,hφ,he⟩ := hk.tendsto_subseq (x := fun n => z n (t n))
    (fun n => (hb _ _ (hz n)).2)
  obtain ⟨d,hd,hl'⟩ := hl x hx
  have hm : sSup S - d < sSup S := by linarith
  obtain ⟨n,h₁,h₂⟩ := ((he.eventually hl').and
    ((ht.comp hφ.tendsto_atTop).eventually (lt_mem_nhds hm))).exists
  rcases h₁ (t (φ n)) (z (φ n)) (hz (φ n)) rfl with hg|⟨w,hw⟩
  · exact hg
  have hn := le_csSup hh (show t (φ n)+d ∈ S from ⟨w,hw⟩)
  change sSup S - d < t (φ n) at h₂
  linarith only [h₂,hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {T d t : ℝ} {z w : ℝ → E}

def splice (z w : ℝ → E) (T s : ℝ) := if s ≤ T then z s else w (s-T)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma before (z w : ℝ → E) (ht : t ≤ T) : splice z w T t = z t :=
  ite_eq_left ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma after (h : w 0 = z T) (ht : T ≤ t) : splice z w T t = w (t-T) := by
  rcases ht.eq_or_lt with e|e
  · subst t;rw [before z w le_rfl,sub_self,h]
  exact ite_eq_right e.not_ge

lemma splice_derivative (ht : t ∈ Icc 0 (T+d)) (h : w 0 = z T)
    (hz : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u)
    (hw : ∀ u ∈ Icc 0 d, HasDerivAt w (F (w u)) u) :
    HasDerivAt (splice z w T) (F (splice z w T t)) t := by
  have hr (u : ℝ) (hu : u ∈ Icc T (T+d)) :
      HasDerivAt (fun a => w (a-T)) (F (w (u-T))) u :=
    HasDerivAt.comp_sub_const u T (hw (u-T)
      ⟨sub_nonneg.mpr hu.1,by linarith only [hu.2]⟩)
  rcases lt_trichotomy t T with h₁|h₁|h₁
  · rw [before z w h₁.le]
    exact (hz t ⟨ht.1,h₁.le⟩).congr_of_eventuallyEq
      (eventually_of_mem (ge_mem_nhds h₁) fun _ hu => before z w hu)
  · subst t
    have hl : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Iic T) T := by
      rw [before z w le_rfl]
      exact (hz T ⟨ht.1,le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => before z w hu) self_mem_Iic
    have hh : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Ici T) T := by
      rw [after h le_rfl]
      exact (hr T ⟨le_rfl,ht.2⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => after h hu) self_mem_Ici
    exact (hl.union hh).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  rw [after h h₁.le]
  exact (hr t ⟨h₁.le,ht.2⟩).congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds h₁) fun _ hu => after h hu)

end

/-! ## First exit -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {z₀ z : ℝ → E} {r T : ℝ} {g : E → ℝ} {P : E → Prop}

structure Extension (F : E → E) (g : E → ℝ) (r : ℝ) (z₀ : ℝ → E)
    (T : ℝ) (z : ℝ → E) : Prop where
  length : r ≤ T
  agrees : EqOn z z₀ (Icc 0 r)
  positive : ∀ u ∈ Icc 0 T, 0 < g (z u)
  motion : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u

structure Reaches (F : E → E) (g : E → ℝ) (P : E → Prop) (r : ℝ) (z₀ : ℝ → E)
    (T : ℝ) (z : ℝ → E) : Prop where
  length : r < T
  agrees : EqOn z z₀ (Icc 0 r)
  positive : ∀ u ∈ Ico 0 T, 0 < g (z u)
  finish : g (z T) = 0
  ordinary : ∀ u ∈ Icc 0 T, P (z u)
  motion : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u

/-- A single first-zero argument applies both to the area and to the
smaller of the two ordered length gaps. -/
lemma first_zero {p : ℝ → ℝ} {a b u : ℝ} (hc : ContinuousOn p (Icc a b))
    (hp : 0 < p a) (hu : u ∈ Icc a b) (hn : p u ≤ 0) :
    ∃ t ∈ Ioc a b, p t = 0 ∧ ∀ x ∈ Ico a t, 0 < p x := by
  have compact := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨t,⟨ht,sign⟩,least⟩ := compact.exists_isMinOn (f := id) ⟨u,hu,hn⟩ continuousOn_id
  change p t ≤ 0 at sign
  have h : a < t := ht.1.lt_of_ne fun e => (e ▸ hp : 0 < p t).not_ge sign
  have before (x : ℝ) (hx : x ∈ Ico a t) : 0 < p x :=
    lt_of_not_ge fun he => hx.2.not_ge
      (least (show x ∈ Icc a b ∩ p ⁻¹' Iic 0 from ⟨⟨hx.1,hx.2.le.trans ht.2⟩,he⟩))
  have lim := (hc t ht).mono_of_mem_nhdsWithin
    (mem_of_superset (Ico_mem_nhdsLT h) (fun _ hw => ⟨hw.1,hw.2.le.trans ht.2⟩))
  exact ⟨t,⟨h,ht.2⟩,le_antisymm sign (ge_of_tendsto lim
    (eventually_of_mem (Ico_mem_nhdsLT h) fun _ hw => (before _ hw).le)),before⟩

lemma past_end (hr : 0 ≤ r) (hg : Continuous g) (ha : ∀ x, 0 < g x → P x)
    (H : Extension F g r z₀ T z) {d : ℝ} (hd : 0 < d)
    {w : ℝ → E} (hw : w 0 = z T)
    (he : ∀ u ∈ Icc 0 d, P (w u) ∧ HasDerivAt w (F (w u)) u) :
    (∃ s y, Reaches F g P r z₀ s y) ∨ ∃ y, Extension F g r z₀ (T+d) y := by
  let y := splice z w T
  have low := hr.trans H.length
  have high : T ≤ T+d := le_add_of_nonneg_right hd.le
  have h₀ : EqOn y z₀ (Icc 0 r) := fun u h =>
    (before z w (h.2.trans H.length)).trans (H.agrees h)
  have hy (u : ℝ) (hu : u ∈ Icc 0 (T+d)) : HasDerivAt y (F (y u)) u :=
    splice_derivative hu hw H.motion (fun s hs => (he s hs).2)
  have hp (u : ℝ) (hu : u ∈ Icc 0 T) : 0 < g (y u) := by
    rw [show y u = z u from before z w hu.2]
    exact H.positive u hu
  have hj (u : ℝ) (hu : u ∈ Icc 0 (T+d)) : P (y u) := by
    rcases le_total u T with h|h
    · exact ha _ (hp _ ⟨hu.1,h⟩)
    rw [show y u = w (u-T) from after hw h]
    exact (he _ ⟨sub_nonneg.mpr h,by linarith only [hu.2]⟩).1
  by_cases h : ∀ u ∈ Icc 0 (T+d), 0 < g (y u)
  · exact Or.inr ⟨y,H.length.trans high,h₀,h,hy⟩
  push Not at h
  obtain ⟨u,hu,hu'⟩ := h
  have hc : ContinuousOn (fun u => g (y u)) (Icc 0 (T+d)) :=
    hg.comp_continuousOn (fun s hs => (hy s hs).continuousAt.continuousWithinAt)
  obtain ⟨s,hs,hz,hb⟩ := first_zero hc (hp 0 (left_mem_Icc.mpr low)) hu hu'
  have hn : T < s := lt_of_not_ge fun h => hz.le.not_gt (hp s ⟨hs.1.le,h⟩)
  exact Or.inl ⟨s,y,H.length.trans_lt hn,h₀,hb,hz,
    fun _ h => hj _ ⟨h.1,h.2.trans hs.2⟩,fun _ h => hy _ ⟨h.1,h.2.trans hs.2⟩⟩

theorem regular_exit [CompleteSpace E] (hr : 0 ≤ r) (hg : Continuous g)
    (ha : ∀ x, 0 < g x → P x) (H : Extension F g r z₀ r z₀)
    {K : Set E} (hk : IsCompact K) {L : ℝ}
    (hb : ∀ T z, Extension F g r z₀ T z → T ≤ L ∧ z T ∈ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
    ∃ T z, Reaches F g P r z₀ T z := by
  refine bounded_extension hk ⟨r,z₀,H⟩ hb ?_
  intro x hx
  obtain ⟨d,hd,hd'⟩ := flow_near (hf x hx) (hp x hx)
  refine ⟨d,hd,?_⟩
  filter_upwards [hd'] with y hy
  obtain ⟨w,hw,he⟩ := hy
  intro t u hu hu'
  exact past_end hr hg ha hu hd (hw.trans hu'.symm) he

end ThreeBody.Release

end
end

/-! # The first alignment as an ordinary Newtonian solution

The state at the final time itself must have three distinct positions.
The equations and the change of labels are valid there as well.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Relabel
variable {E : Type*}

def cycle (Q : Bodies E) : Bodies E := (Q.2.1,Q.2.2,Q.1)
def flip (Q : Bodies E) : Bodies E := (Q.1,Q.2.2,Q.2.1)
def next (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩
def reverse (M : Masses) : Masses :=
  ⟨M.m₁,M.m₃,M.m₂,M.G,M.h₁,M.h₃,M.h₂,M.grav⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V : Bodies E} {M : Masses} {T : ℝ} {q v : ℝ → Bodies E} {b : E}

lemma pull_swap (x y : E) : pull (x-y) = -pull (y-x) := by
  rw [← neg_sub y x,pull,norm_neg,smul_neg,pull]

theorem cycle_accel (M : Masses) (Q : Bodies E) :
    cycle (M.accel Q) = (next M).accel (cycle Q) := by
  simp only [cycle,next,Masses.accel,pull_swap Q.1 Q.2.2,pull_swap Q.1 Q.2.1]
  ext <;> module

theorem flip_accel (M : Masses) (Q : Bodies E) :
    flip (M.accel Q) = (reverse M).accel (flip Q) := by
  simp only [flip,reverse,Masses.accel,pull_swap Q.2.1 Q.2.2]
  ext <;> module

end ThreeBody.Relabel

namespace ThreeBody.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def r12 (Q V : Bodies E) := ⟪leftGap Q,leftGap V⟫
def r13 (Q V : Bodies E) := ⟪Q.2.2-Q.1,V.2.2-V.1⟫
end ThreeBody.Round

namespace ThreeBody.Release
open ThreeBody.Uniform ThreeBody.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {T r t : ℝ} {q v : ℝ → Bodies E}

abbrev State (E : Type*) := Bodies E × Bodies E

def field (M : Masses) (z : State E) : State E := (z.2,M.accel z.1)

theorem field_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 (field M) (Q,V) :=
  contDiffAt_snd.prodMk ((accel_regular M h).comp (Q,V) contDiffAt_fst)

theorem field_smooth (M : Masses) (hq : triangle Q) : ContDiffAt ℝ 1 (field M) (Q,V) := by
  exact field_regular M (Sundman.ordinary_triangle M hq)

theorem nearby_triangle (hq : triangle Q) : ∀ᶠ q in 𝓝 Q, triangle q := by
  unfold triangle Variational.independent leftGap rightGap at *
  exact (show Continuous (fun q : Bodies E =>
    ‖q.2.1-q.1‖^2 * ‖q.2.2-q.2.1‖^2 - ⟪q.2.1-q.1,q.2.2-q.2.1⟫^2) by
      fun_prop).continuousAt.eventually (lt_mem_nhds hq)

/-! ## Derivatives at a tie and small changes at release -/

def gap (Q : Bodies E) := d12 Q - d13 Q
def rate (Q V : Bodies E) := 2*(r12 Q V-r13 Q V)
def curvature (M : Masses) (Q V : Bodies E) := 2*gap V+rate Q (M.accel Q)

lemma rate_rest (Q : Bodies E) : rate Q 0 = 0 := by simp [rate,r12,r13,leftGap]
lemma curvature_rest (M : Masses) (Q : Bodies E) : curvature M Q 0 = rate Q (M.accel Q) := by
  simp [curvature,gap,d12,d13]

omit [InnerProductSpace ℝ E] in
lemma gap_cont : Continuous (gap (E := E)) := by unfold gap d12 d13; fun_prop

lemma curvature_cont (M : Masses) (hq : triangle Q) (V : Bodies E) :
    ContinuousAt (fun z : State E => curvature M z.1 z.2) (Q,V) := by
  have ha : ContinuousAt (fun z : State E => M.accel z.1) (Q,V) :=
    (field_smooth M hq (V := V)).continuousAt.snd
  unfold curvature gap d12 d13 rate r12 r13 leftGap
  fun_prop

lemma arms_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => (q s).2.1-(q s).1) (V.2.1-V.1) t ∧
    HasDerivAt (fun s => (q s).2.2-(q s).1) (V.2.2-V.1) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) V.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) V.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) V.2.2 t := h.snd.snd
  exact ⟨h₂.sub h₁,h₃.sub h₁⟩

lemma Drop.rate_deriv (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => rate (q s) (v s)) (curvature M (q t) (v t)) t := by
  have d := arms_deriv (H.speed t ht)
  have a := arms_deriv (H.newton t ht)
  convert! (((d.1.inner ℝ a.1).sub
    (d.2.inner ℝ a.2)).const_mul 2) using 1
  simp only [curvature,rate,gap,r12,r13,leftGap,d12,d13,real_inner_self_eq_norm_sq]
  ring

/-- At equal arms only the difference of the base masses survives.
All quantities are in physical time. -/
theorem equal_arms (M : Masses) (he : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖) :
    curvature M Q 0 = M.G*(M.m₃-M.m₂)*d23 Q*
      ((‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.2.1‖^3)⁻¹) := by
  rw [curvature_rest,rate,r12,r13]
  have hb : Q.2.2-Q.2.1 = (Q.2.2-Q.1)-(Q.2.1-Q.1) := by abel
  unfold leftGap Masses.accel pull d23
  rw [hb]
  generalize Q.2.1-Q.1 = u, Q.2.2-Q.1 = w at he ⊢
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,inner_neg_right,
    real_inner_self_eq_norm_sq,real_inner_comm w u,norm_sub_sq_real,he]
  ring

def scalene (Q : Bodies E) :=
  d12 Q ≠ d13 Q ∧ d12 Q ≠ d23 Q ∧ d13 Q ≠ d23 Q

/-- The three unordered comparisons, using squared lengths. A positive
product means that the same member of the pair is longer at both times. -/
def SameOrder (X Y : Bodies E) :=
  0 < gap X*gap Y ∧
  0 < (d23 X-d12 X)*(d23 Y-d12 Y) ∧
  0 < (d13 X-d23 X)*(d13 Y-d23 Y)

omit [InnerProductSpace ℝ E] in
lemma cycle_sides (Q : Bodies E) :
    d12 (Relabel.cycle Q) = d23 Q ∧ d23 (Relabel.cycle Q) = d13 Q ∧
    d13 (Relabel.cycle Q) = d12 Q := by
  unfold Relabel.cycle d12 d13 d23
  simp only [norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1,and_self]

omit [InnerProductSpace ℝ E] in
lemma cycle_scalene (h : scalene Q) : scalene (Relabel.cycle Q) := by
  obtain ⟨a,b,c⟩ := cycle_sides Q
  rw [scalene,a,b,c]
  exact ⟨h.2.1.symm,h.2.2.symm,h.1⟩

omit [InnerProductSpace ℝ E] in
lemma gap_cycle (Q : Bodies E) : gap (Relabel.cycle Q) = d23 Q-d12 Q := by
  rw [gap,(cycle_sides Q).1,(cycle_sides Q).2.2]

def shift (Q : Bodies E) (u : ℝ) := (Q.1-u • rightGap Q,Q.2.1,Q.2.2)

lemma gap_inner (Q : Bodies E) :
    gap Q = -2*⟪leftGap Q,rightGap Q⟫-d23 Q := by
  unfold gap d12 d13 d23
  rw [← gap_sum,norm_add_sq_real]
  unfold leftGap rightGap
  ring

lemma gap_shift (Q : Bodies E) (u : ℝ) :
    gap (shift Q u) = gap Q - 2*u*d23 Q := by
  have h : leftGap (shift Q u) = leftGap Q + u • rightGap Q := by
    unfold leftGap shift; dsimp; abel
  rw [gap_inner,gap_inner,h,show rightGap (shift Q u) = rightGap Q from rfl,
    show d23 (shift Q u) = d23 Q from rfl,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold rightGap d23
  ring

lemma shift_tendsto (Q : Bodies E) (s : ℝ) :
    Tendsto (fun u => shift Q (s*u)) (𝓝[>] 0) (𝓝 Q) := by
  have hc : Continuous (fun u : ℝ => shift Q (s*u)) := by
    unfold shift
    fun_prop
  simpa [shift] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

/-! ## Motion up to the first zero of area -/

def phase (q v : ℝ → Bodies E) := fun t => (q t,v t)
def area (z : State E) := ‖leftGap z.1‖^2 * ‖rightGap z.1‖^2 - ⟪leftGap z.1,rightGap z.1⟫^2
def regular (z : State E) := Sundman.ordinary z.1
omit [InnerProductSpace ℝ E] in
lemma regular_near {p : State E} (hp : regular p) : ∀ᶠ w in 𝓝 p, regular w := by
  have h : ContinuousAt (fun z : State E => z.1) p := continuousAt_fst
  have a := h.snd.fst.sub h.fst
  have b := h.snd.snd.sub h.snd.fst
  unfold regular Sundman.ordinary Gaps.regular at hp
  filter_upwards [a.norm.eventually (lt_mem_nhds hp.1),b.norm.eventually (lt_mem_nhds hp.2.1),
    (a.add b).norm.eventually (lt_mem_nhds hp.2.2)] with s ha hb hc
  exact ⟨ha,hb,hc⟩

theorem continuous_release [CompleteSpace E] (M : Masses) (hq : triangle Q)
    {P : State E → Prop} (hp : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), P z) :
    ∃ T : ℝ, 0 < T ∧ ∃ f : Bodies E → ℝ → State E, ContinuousAt (fun X => f X T) Q ∧
      ∀ᶠ X in 𝓝 Q, (f X 0).1 = X ∧
        Drop M T (fun t => (f X t).1) (fun t => (f X t).2) ∧ ∀ t ∈ Icc 0 T, P (f X t) := by
  have hq' : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), triangle z.1 :=
    (continuous_fst.tendsto (Q,(0:Bodies E))).eventually (nearby_triangle hq)
  obtain ⟨T,hT,α,hα,h⟩ := flow_family (field_smooth M hq) (hq'.and hp)
  have hpair : Tendsto (fun X : Bodies E => (X,(0:Bodies E))) (𝓝 Q) (𝓝 (Q,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨T,hT,fun X => α (X,0),hα.tendsto.comp hpair,?_⟩
  filter_upwards [hpair.eventually h] with X hX
  exact ⟨congrArg Prod.fst hX.1,⟨hT,congrArg Prod.snd hX.1,fun t ht => (hX.2 t ht).1.1,
    fun t ht => (hX.2 t ht).2.fst,fun t ht => (hX.2 t ht).2.snd⟩,
    fun t ht => (hX.2 t ht).1.2⟩

/-! ## Identifying the middle body -/

def Middle (Q : Bodies E) := ∃ k : ℝ, 0 < k ∧ rightGap Q = k • leftGap Q

theorem line_inner {u w : E} (hu : 0 < ‖u‖) (hw : 0 < ‖w‖)
    (he : ‖u‖^2 * ‖w‖^2 - ⟪u,w⟫^2 = 0)
    (ha : ‖u‖^2 ≤ ‖u+w‖^2) (hb : ‖w‖^2 ≤ ‖u+w‖^2) : 0 < ⟪u,w⟫ := by
  rw [norm_add_sq_real] at ha hb
  by_contra! h
  have hp : 0 < ‖u‖^2 * ‖w‖^2 := mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hw)
  have hh : 0 ≤ -2 * ⟪u,w⟫ := by linarith
  have hx : -2 * ⟪u,w⟫ ≤ ‖u‖^2 := by linarith
  have hy : -2 * ⟪u,w⟫ ≤ ‖w‖^2 := by linarith
  nlinarith only [hp,he,mul_le_mul hx hy hh (sq_nonneg _)]

theorem same_ray {u w : E} (hu : 0 < ‖u‖) (hh : 0 < ⟪u,w⟫)
    (he : ‖u‖^2 * ‖w‖^2 - ⟪u,w⟫^2 = 0) : ∃ k : ℝ, 0 < k ∧ w = k • u := by
  refine ⟨⟪u,w⟫/‖u‖^2,div_pos hh (sq_pos_of_pos hu),sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm w u]
  field_simp
  rw [real_inner_comm u w]
  nlinarith only [he]

theorem middle_of_largest (ho : Sundman.ordinary Q) (he : area (Q,V) = 0)
    (ha : d12 Q ≤ d13 Q) (hb : d23 Q ≤ d13 Q) :
    Middle Q ∧ d12 Q < d13 Q ∧ d23 Q < d13 Q := by
  unfold d13 at *
  rw [← gap_sum] at *
  have hh := line_inner ho.1 ho.2.1 he ha hb
  refine ⟨same_ray ho.1 hh he,?_⟩
  change ‖leftGap Q‖^2 < _ ∧ ‖rightGap Q‖^2 < _
  rw [norm_add_sq_real]
  constructor <;> nlinarith only [hh,sq_nonneg ‖leftGap Q‖,sq_nonneg ‖rightGap Q‖]

/-- The bodies start at rest. The equations hold throughout the closed
interval, with no collisions. The first zero of area is the endpoint. -/
structure FirstLine (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  ordinary : ∀ u ∈ Icc 0 T, Sundman.ordinary (q u)
  speed : ∀ u ∈ Icc 0 T, HasDerivAt q (v u) u
  newton : ∀ u ∈ Icc 0 T, HasDerivAt v (M.accel (q u)) u
  rank : ∀ u ∈ Ico 0 T, triangle (q u)
  finish : area (q T,v T) = 0

lemma FirstLine.not_triangle (H : FirstLine M T q v) : ¬triangle (q T) :=
  not_lt.mpr H.finish.le

theorem FirstLine.unique {p w : ℝ → Bodies E} (H : FirstLine M T q v)
    (G : FirstLine M r p w) (he : q 0 = p 0) :
    T = r ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  have hs : Icc 0 (min T r) ⊆ Icc 0 T := Icc_subset_Icc le_rfl (min_le_left _ _)
  have ht : Icc 0 (min T r) ⊆ Icc 0 r := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hu := unique_regular (F := field M) (f := phase q v) (g := phase p w)
    (a := 0) (b := min T r)
    (fun t h => (H.speed t (hs h)).prodMk (H.newton t (hs h)))
    (fun t h => (G.speed t (ht h)).prodMk (G.newton t (ht h)))
    (fun t h => field_regular M (H.ordinary t (hs h)))
    (fun t h => field_regular M (G.ordinary t (ht h)))
    (by unfold phase;rw [H.rest,G.rest,he])
  rcases lt_trichotomy T r with h|h|h
  · rw [min_eq_left h.le] at hu
    have he' : q T = p T := congrArg Prod.fst (hu (right_mem_Icc.mpr H.time.le))
    exact (H.not_triangle (he'.symm ▸ G.rank T ⟨H.time.le,h⟩)).elim
  · rw [min_eq_left h.le] at hu
    exact ⟨h,fun _ ha => congrArg Prod.fst (hu ha),fun _ ha => congrArg Prod.snd (hu ha)⟩
  rw [min_eq_right h.le] at hu
  have he' : q r = p r := congrArg Prod.fst (hu (right_mem_Icc.mpr G.time.le))
  exact (G.not_triangle (he' ▸ H.rank r ⟨G.time.le,h⟩)).elim

def Lands (M : Masses) (X : Bodies E) :=
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ Middle (q T) ∧ d12 (q T) < d13 (q T) ∧
    d23 (q T) < d13 (q T)

lemma area_cycle (Q V : Bodies E) :
    area (Relabel.cycle Q,Relabel.cycle V) = area (Q,V) := by
  have hx : leftGap (Relabel.cycle Q) = rightGap Q := rfl
  have hy : rightGap (Relabel.cycle Q) = -(leftGap Q+rightGap Q) := by
    rw [gap_sum,neg_sub]
    rfl
  unfold area
  dsimp only
  rw [hx,hy,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm (rightGap Q) (leftGap Q)]
  ring

lemma area_flip (Q V : Bodies E) :
    area (Relabel.flip Q,Relabel.flip V) = area (Q,V) := by
  have hx : leftGap (Relabel.flip Q) = leftGap Q+rightGap Q := by rw [gap_sum];rfl
  have hy : rightGap (Relabel.flip Q) = -rightGap Q := by unfold rightGap Relabel.flip;simp
  unfold area
  dsimp only
  rw [hx,hy,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_left,real_inner_self_eq_norm_sq]
  ring

lemma _root_.ThreeBody.Relabel.cycle_rank (h : triangle Q) : triangle (Relabel.cycle Q) := by
  show 0 < area (Relabel.cycle Q,Relabel.cycle Q)
  rw [area_cycle]
  exact h

lemma _root_.ThreeBody.Relabel.flip_rank (h : triangle Q) : triangle (Relabel.flip Q) := by
  show 0 < area (Relabel.flip Q,Relabel.flip Q)
  rw [area_flip]
  exact h

omit [InnerProductSpace ℝ E] in
lemma ordinary_cycle (h : Sundman.ordinary Q) : Sundman.ordinary (Relabel.cycle Q) := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths h
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  simpa only [leftGap,rightGap,Relabel.cycle,norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1]
    using And.intro hb (And.intro hc ha)

omit [InnerProductSpace ℝ E] in
lemma ordinary_flip (h : Sundman.ordinary Q) : Sundman.ordinary (Relabel.flip Q) := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths h
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  simpa only [leftGap,rightGap,Relabel.flip,norm_sub_rev Q.2.1 Q.2.2]
    using And.intro hc (And.intro hb ha)

theorem FirstLine.cycle (H : FirstLine M T q v) :
    FirstLine (Relabel.next M) T (fun t => Relabel.cycle (q t))
      (fun t => Relabel.cycle (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => ordinary_cycle (H.ordinary t h),?_,?_,
    fun t h => Relabel.cycle_rank (H.rank t h),(area_cycle _ _).trans H.finish⟩
  · intro t ht
    have h := H.speed t ht
    exact h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)
  intro t ht
  rw [← Relabel.cycle_accel]
  have h := H.newton t ht
  exact h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

theorem FirstLine.reverse (H : FirstLine M T q v) :
    FirstLine (Relabel.reverse M) T (fun t => Relabel.flip (q t))
      (fun t => Relabel.flip (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => ordinary_flip (H.ordinary t h),?_,?_,
    fun t h => Relabel.flip_rank (H.rank t h),(area_flip _ _).trans H.finish⟩
  · intro t ht
    have h := H.speed t ht
    exact h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)
  intro t ht
  rw [← Relabel.flip_accel]
  have h := H.newton t ht
  exact h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)

omit [InnerProductSpace ℝ E] in
lemma flip_sides (Q : Bodies E) : d12 (Relabel.flip Q) = d13 Q ∧ d23 (Relabel.flip Q) = d23 Q ∧
    d13 (Relabel.flip Q) = d12 Q := by
  exact ⟨rfl,by unfold d23 Relabel.flip;dsimp only;rw [norm_sub_rev],rfl⟩

end ThreeBody.Release

end
end

/-! # Three oriented sides and their Newtonian torques -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Scalene
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
end ThreeBody.Scalene

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

/-- Both choices of orientation give the same squared area. -/
def det (σ : ℝ) (u w : Plane) := σ * (u 0 * w 1 - u 1 * w 0)
def S (σ : ℝ) (Q : Bodies Plane) := det σ (leftGap Q) (rightGap Q)
def D (σ : ℝ) (Q V : Bodies Plane) :=
  det σ (leftGap V) (rightGap Q) + det σ (leftGap Q) (rightGap V)

def A (Q : Bodies Plane) := -gap Q
def B (Q : Bodies Plane) := -gap (cycle Q)

/-- P, J, K are the signed angular momenta per unit reduced mass for
the edges 23, 31, 12 respectively. R is a mixed determinant. -/
def P (σ : ℝ) (Q V : Bodies Plane) := det σ (rightGap Q) (rightGap V)
def J (σ : ℝ) (Q V : Bodies Plane) := P σ (cycle Q) (cycle V)
def K (σ : ℝ) (Q V : Bodies Plane) := det σ (leftGap Q) (leftGap V)
def R (σ : ℝ) (Q V : Bodies Plane) := det σ (leftGap Q) (rightGap V)

lemma A_pos : 0 < A Q ↔ d12 Q < d13 Q := by simp [A,gap]
lemma B_pos : 0 < B Q ↔ d23 Q < d12 Q := by simp [B,gap_cycle]

lemma det_sq (h : σ^2 = 1) (x y : Plane) :
    det σ x y ^ 2 = ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫^2 := by
  rw [det,mul_pow,h]
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

lemma square (h : σ^2 = 1) (Q V : Bodies Plane) : S σ Q ^ 2 = area (Q,V) :=
  det_sq h _ _

lemma oriented (h : σ^2 = 1) (hs : 0 < S σ Q) : triangle Q := by
  show 0 < area (Q,Q)
  rw [← square h]
  exact sq_pos_of_pos hs

lemma orientation (h : triangle Q) : ∃ σ : ℝ, σ^2 = 1 ∧ 0 < S σ Q := by
  have hsq : 0 < S 1 Q ^ 2 := by rw [square (by norm_num) Q Q]; exact h
  rcases lt_or_gt_of_ne (show S 1 Q ≠ 0 by intro he; rw [he] at hsq; norm_num at hsq) with hn|hp
  · exact ⟨-1,by norm_num,by simpa only [S,det,neg_mul,neg_pos] using hn⟩
  exact ⟨1,by norm_num,hp⟩

lemma S_cycle (σ : ℝ) (Q : Bodies Plane) : S σ (cycle Q) = S σ Q := by
  simp only [S,cycle,leftGap,rightGap,det,PiLp.sub_apply]
  ring

lemma D_cycle (σ : ℝ) (Q V : Bodies Plane) : D σ (cycle Q) (cycle V) = D σ Q V := by
  simp [D,cycle,leftGap,rightGap,det]
  ring

/-- The area and difference of squared lengths have a Wronskian linear in
the three signed angular momenta. No division at alignment is needed. -/
private lemma wronskian (σ : ℝ) (a c u w : Plane) :
    det σ c a * (2*(⟪c+a,w+u⟫-⟪c,w⟫)) -
      (det σ w a + det σ c u)*(‖c+a‖^2-‖c‖^2) =
      (‖c+a‖^2+‖c‖^2)*(-det σ a u) +
      ‖a‖^2*(det σ (-(c+a)) (-(w+u)) + det σ c w) := by
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ,det]
  norm_num
  ring

theorem first (σ : ℝ) (Q V : Bodies Plane) :
    S σ Q * (-rate Q V) - D σ Q V * A Q =
      (d13 Q+d12 Q)*(-P σ Q V) + d23 Q*(J σ Q V+K σ Q V) := by
  have he := wronskian σ (rightGap Q) (leftGap Q) (rightGap V) (leftGap V)
  rw [gap_sum,gap_sum,neg_sub,neg_sub] at he
  unfold A gap rate Round.r12 Round.r13 d13 d12 d23
  rw [← mul_neg,neg_sub,neg_sub]
  exact he

theorem second (σ : ℝ) (Q V : Bodies Plane) :
    S σ Q * (-rate (cycle Q) (cycle V)) - D σ Q V * B Q =
      (d12 Q+d23 Q)*(-J σ Q V) + d13 Q*(K σ Q V+P σ Q V) := by
  have he := first σ (cycle Q) (cycle V)
  rw [S_cycle,D_cycle,(cycle_sides Q).2.2,(cycle_sides Q).1,(cycle_sides Q).2.1] at he
  exact he

lemma det_deriv {x y : ℝ → Plane} {u w : Plane} (σ : ℝ)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => det σ (x s) (y s)) (det σ u (y t) + det σ (x t) w) t := by
  have proj {z : ℝ → Plane} {a : Plane} (h : HasDerivAt z a t) (i : Fin 2) :
      HasDerivAt (fun s => z s i) (a i) t :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  convert! ((((proj hx 0).mul (proj hy 1)).sub
    ((proj hx 1).mul (proj hy 0))).const_mul σ) using 1
  unfold det
  ring

lemma a_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => rightGap (q s)) (rightGap V) t :=
  HasDerivAt.sub (show HasDerivAt (fun s => (q s).2.2) V.2.2 t from h.snd.snd)
    (show HasDerivAt (fun s => (q s).2.1) V.2.1 t from h.snd.fst)

lemma S_deriv (σ : ℝ) (h : HasDerivAt q V t) :
    HasDerivAt (fun s => S σ (q s)) (D σ (q t) V) t :=
  det_deriv σ (arms_deriv h).1 (a_deriv h)

lemma cycle_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => cycle (q s)) (cycle V) t :=
  h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

lemma A_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => A (q s)) (-rate (q t) V) t := by
  obtain ⟨hu,hw⟩ := arms_deriv h
  convert! (hu.norm_sq.sub hw.norm_sq).neg using 1
  simp only [rate,Round.r12,Round.r13,leftGap]
  ring

/-! ## Newton’s equations for the three opposite sides -/

/-- F is G divided by the cube of length 23. U and W are the differences
between the successive values of this coefficient for the short, middle
and long sides. -/
def F (M : Masses) (Q : Bodies Plane) := M.G * (‖rightGap Q‖^3)⁻¹
def U (M : Masses) (Q : Bodies Plane) := F M Q - F M (cycle (cycle Q))
def W (M : Masses) (Q : Bodies Plane) := F M (cycle (cycle Q)) - F M (cycle Q)
def C (M : Masses) (Q : Bodies Plane) := (M.m₂+M.m₃)*F M Q + M.m₁*F M (cycle Q)

lemma force (M : Masses) (Q : Bodies Plane) :
    rightGap (M.accel Q) = (-C M Q) • rightGap Q + (M.m₁ * W M Q) • leftGap Q := by
  simp only [C,W,F,cycle,rightGap,leftGap,Masses.accel,pull,norm_sub_rev Q.1 Q.2.2]
  module

lemma factors (M : Masses) (h : Sundman.ordinary Q) (ha : 0 < A Q) (hb : 0 < B Q) :
    0 < U M Q ∧ 0 < W M Q ∧ 0 < C M Q := by
  obtain ⟨hc,ha',hb'⟩ := Sundman.lengths h
  have ord {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a^2 < b^2) :
      M.G * (b^3)⁻¹ < M.G * (a^3)⁻¹ :=
    mul_lt_mul_of_pos_left ((inv_lt_inv₀ (by positivity : 0 < b^3) (by positivity)).2
      (pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 2 (by positivity) ab) a0.le (by decide))) M.grav
  simp only [U,W,C,F,cycle,rightGap,norm_sub_rev Q.1 Q.2.2,sub_pos]
  exact ⟨ord ha' hc (B_pos.mp hb),ord hc hb' (A_pos.mp ha),
    add_pos (mul_pos (add_pos M.h₂ M.h₃) (mul_pos M.grav (by positivity)))
      (mul_pos M.h₁ (mul_pos M.grav (by positivity)))⟩

lemma P_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => P σ (q s) (v s)) (-(M.m₁*W M (q t))*S σ (q t)) t := by
  convert! det_deriv σ (a_deriv h) (a_deriv k) using 1
  rw [force]
  simp only [S,det,leftGap,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma J_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => J σ (q s) (v s)) (-(M.m₂*U M (q t))*S σ (q t)) t := by
  have kv := cycle_deriv k
  rw [cycle_accel] at kv
  have e := P_deriv (q := fun s => cycle (q s)) (v := fun s => cycle (v s)) (M := Relabel.next M) σ (cycle_deriv h) kv
  rw [S_cycle] at e
  exact e

lemma K_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => K σ (q s) (v s)) (M.m₃*(U M (q t)+W M (q t))*S σ (q t)) t := by
  have kv := cycle_deriv k
  rw [cycle_accel] at kv
  have e := J_deriv (q := fun s => cycle (q s)) (v := fun s => cycle (v s)) (M := Relabel.next M) σ (cycle_deriv h) kv
  rw [S_cycle] at e
  convert! e using 1
  simp only [U,W,Relabel.next,cycle,F]
  ring

lemma R_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => R σ (q s) (v s))
      (S σ (v t) - C M (q t)*S σ (q t)) t := by
  convert! det_deriv σ (arms_deriv h).1 (a_deriv k) using 1
  rw [force]
  simp only [S,det,leftGap,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma cross (σ : ℝ) (Q V : Bodies Plane) :
    S σ Q*S σ V - D σ Q V*R σ Q V =
      P σ Q V*K σ Q V - R σ Q V^2 := by
  unfold S D R P K det
  ring

end ThreeBody.Release.Planar

end
end

/-! # Preservation of the order, including the first zero of area -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

/-- The side opposite a largest mass is to be of intermediate length. -/
def heavy (M : Masses) := M.m₁ ≤ M.m₃ ∧ M.m₂ ≤ M.m₃
def sorted (Q : Bodies Plane) := 0 < A Q ∧ 0 < B Q
def inward (σ : ℝ) (Q V : Bodies Plane) :=
  0 < -P σ Q V ∧ 0 < -J σ Q V ∧ 0 < J σ Q V + K σ Q V ∧ 0 < K σ Q V + P σ Q V

/-- Allow an alignment at the right endpoint. -/
structure Arc (M : Masses) (σ T : ℝ) (q v : ℝ → Bodies Plane) : Prop where
  free : ∀ t ∈ Icc 0 T, Sundman.ordinary (q t)
  speed : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Icc 0 T, HasDerivAt v (M.accel (q t)) t
  positive : ∀ t ∈ Ico 0 T, 0 < S σ (q t)

lemma grow {f d : ℝ → ℝ} (h : s < t)
    (hf : ∀ u ∈ Icc s t, HasDerivAt f (d u) u)
    (hd : ∀ u ∈ Ioo s t, 0 < d u) : f s < f t := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d h
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => hf u (Ioo_subset_Icc_self hu))
  have hpos := hd c hc
  rwa [he,lt_div_iff₀ (sub_pos.mpr h),zero_mul,sub_pos] at hpos

/-- While the sides are in order, Newton's equations sign the four
combinations that occur in the two Wronskians. We also retain the increase
in −P for the collision estimate. -/
lemma Arc.gain (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (ht : t ≤ T) (h : s < t)
    (ho : ∀ u ∈ Ioo s t, sorted (q u))
    (hi : v s = 0 ∨ inward σ (q s) (v s)) :
    inward σ (q t) (v t) ∧ -P σ (q s) (v s) < -P σ (q t) (v t) := by
  have onI := Icc_subset_Icc hs ht
  have hp (u : ℝ) (hu : u ∈ Icc s t) :=
    P_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))
  have hj (u : ℝ) (hu : u ∈ Icc s t) :=
    J_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))
  have hk (u : ℝ) (hu : u ∈ Icc s t) :=
    K_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))
  have signs (u : ℝ) (hu : u ∈ Ioo s t) :
      0 < S σ (q u) ∧ 0 < U M (q u) ∧ 0 < W M (q u) := by
    have hg := factors M (H.free _ (onI (Ioo_subset_Icc_self hu))) (ho u hu).1 (ho u hu).2
    exact ⟨H.positive u ⟨hs.trans hu.1.le,hu.2.trans_le ht⟩,hg.1,hg.2.1⟩
  have a := grow h (fun u hu => (hp u hu).neg) fun u hu => by
    obtain ⟨hS,_,hW⟩ := signs u hu
    rw [neg_mul,neg_neg]
    exact mul_pos (mul_pos M.h₁ hW) hS
  have b := grow h (fun u hu => (hj u hu).neg) fun u hu => by
    obtain ⟨hS,hU,_⟩ := signs u hu
    rw [neg_mul,neg_neg]
    exact mul_pos (mul_pos M.h₂ hU) hS
  have c := grow h (fun u hu => (hj u hu).add (hk u hu)) fun u hu => by
    obtain ⟨hS,hU,hW⟩ := signs u hu
    rw [← add_mul]
    apply mul_pos _ hS
    linarith only [mul_nonneg (sub_nonneg.mpr hm.2) hU.le, mul_pos M.h₃ hW]
  have d := grow h (fun u hu => (hk u hu).add (hp u hu)) fun u hu => by
    obtain ⟨hS,hU,hW⟩ := signs u hu
    rw [← add_mul]
    apply mul_pos _ hS
    linarith only [mul_nonneg (sub_nonneg.mpr hm.1) hW.le, mul_pos M.h₃ hU]
  refine ⟨?_,a⟩
  rcases hi with hi|⟨i,j,k,l⟩
  · simpa [hi,P,J,K,det,rightGap,leftGap,cycle,inward] using And.intro a (And.intro b (And.intro c d))
  exact ⟨i.trans a,j.trans b,k.trans c,l.trans d⟩

/-! ## A first tie is impossible, even at alignment -/

/-- A function positive to the left cannot first vanish with positive slope. -/
lemma boundary {f : ℝ → ℝ} {d : ℝ} (h : s < t) (hp : ∀ u ∈ Ioo s t, 0 < f u)
    (hd : HasDerivAt f d t) (hzero : f t = 0) : d ≤ 0 := by
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT h] with u hu
  rw [slope_def_field,hzero,sub_zero]
  exact (div_neg_of_pos_of_neg (hp u hu) (sub_neg.mpr hu.2)).le

/-- At a first tie the left derivative of one gap is nonpositive.
Its Wronskian is strictly positive, even if the endpoint has S = 0. -/
lemma Arc.keep (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (ho : sorted (q s)) (hi : v s = 0 ∨ inward σ (q s) (v s)) :
    ∀ t ∈ Icc s T, sorted (q t) := by
  have hw : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  let g := fun t => min (A (q t)) (B (q t))
  have cont : ContinuousOn g (Icc s T) := fun t ht =>
    ((A_deriv (H.speed t (hw ht))).continuousAt.min
      (A_deriv (cycle_deriv (H.speed t (hw ht)))).continuousAt).mono_left nhdsWithin_le_nhds
  intro u hu
  by_contra bad
  obtain ⟨t,⟨st,ht⟩,tie,prior⟩ := first_zero cont (lt_min ho.1 ho.2) hu
    (le_of_not_gt (fun h => bad (lt_min_iff.mp h)))
  have before (w : ℝ) (h : w ∈ Ioo s t) : sorted (q w) :=
    lt_min_iff.mp (prior w (Ioo_subset_Ico_self h))
  have mem := hw (show t ∈ Icc s T from ⟨st.le,ht⟩)
  obtain ⟨hp,hj,hjk,hkp⟩ := (H.gain hm hs ht st before hi).1
  have hv := H.speed t mem
  have area_nonneg : 0 ≤ S σ (q t) := ge_of_tendsto
    ((S_deriv σ hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT st) fun w h =>
      (H.positive w ⟨hs.trans h.1.le,h.2.trans_le ht⟩).le)
  obtain ⟨hx,hy,hz⟩ := Sundman.lengths (H.free t mem)
  have x : 0 < d12 (q t) := sq_pos_of_pos hx
  have y : 0 < d23 (q t) := sq_pos_of_pos hy
  have z : 0 < d13 (q t) := sq_pos_of_pos hz
  rcases min_choice (A (q t)) (B (q t)) with e|e
  · have he := e.symm.trans tie
    have hd := boundary st (fun w h => (before w h).1) (A_deriv hv) he
    have eq := first σ (q t) (v t)
    rw [he,mul_zero,sub_zero] at eq
    exact (mul_nonpos_of_nonneg_of_nonpos area_nonneg hd).not_gt
      (eq.symm ▸ add_pos (mul_pos (add_pos z x) hp) (mul_pos y hjk))
  have he := e.symm.trans tie
  have hd := boundary (f := fun w => B (q w)) st
    (fun w h => (before w h).2) (A_deriv (cycle_deriv hv)) he
  have eq := second σ (q t) (v t)
  rw [he,mul_zero,sub_zero] at eq
  exact (mul_nonpos_of_nonneg_of_nonpos area_nonneg hd).not_gt
    (eq.symm ▸ add_pos (mul_pos (add_pos x y) hj) (mul_pos z hkp))

/-! ## A finite deadline from the rate of contraction -/

def closing (σ : ℝ) (Q V : Bodies Plane) := -(R σ Q V) / S σ Q

private lemma riccati {f d : ℝ → ℝ} (h : s < T)
    (hf : ∀ u ∈ Icc s T, HasDerivAt f (d u) u)
    (hd : ∀ u ∈ Ioo s T, f u ^ 2 < d u) :
    f s < f T ∧ (0 < f s → T < s + (f s)⁻¹) := by
  have inc {t : ℝ} (ht : t ∈ Ioc s T) : f s < f t :=
    grow ht.1 (fun u hu => hf u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => (sq_nonneg _).trans_lt (hd u ⟨hu.1,hu.2.trans_le ht.2⟩))
  refine ⟨inc ⟨h,le_rfl⟩,fun hp => ?_⟩
  have pos {t : ℝ} (ht : t ∈ Icc s T) : 0 < f t := by
    rcases ht.1.eq_or_lt with he|he
    · rwa [← he]
    exact hp.trans (inc ⟨he,ht.2⟩)
  have less := grow h (fun u hu =>
    (((hf u hu).inv (pos hu).ne').add (hasDerivAt_id' u)).neg) fun u hu => by
      have hu' := pos (Ioo_subset_Icc_self hu)
      rw [neg_pos,neg_div,neg_add_lt_iff_lt_add,add_zero,lt_div_iff₀ (sq_pos_of_pos hu'),one_mul]
      exact hd u hu
  change -((f s)⁻¹ + s) < -((f T)⁻¹ + T) at less
  linarith only [less, inv_pos.mpr (pos (right_mem_Icc.mpr h.le))]

/-- The closing rate −R/S satisfies x' > x². Once x > 0 the time
remaining in a nondegenerate triangle is less than 1/x. -/
lemma Arc.time (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (h : s < T) (hT : 0 < S σ (q T))
    (hi : v s = 0 ∨ inward σ (q s) (v s))
    (ho : ∀ t ∈ Ioo s T, sorted (q t)) :
    closing σ (q s) (v s) < closing σ (q T) (v T) ∧
    (0 < closing σ (q s) (v s) → T < s + (closing σ (q s) (v s))⁻¹) := by
  have onI : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  have pos (u : ℝ) (hu : u ∈ Icc s T) : 0 < S σ (q u) := by
    rcases hu.2.eq_or_lt with he|he
    · rwa [he]
    exact H.positive u ⟨hs.trans hu.1,he⟩
  have hd (u : ℝ) (hu : u ∈ Icc s T) :=
    ((R_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))).neg.div
      (S_deriv σ (H.speed u (onI hu))) (pos u hu).ne')
  refine riccati h hd ?_
  intro u hu
  have hw := Ioo_subset_Icc_self hu
  obtain ⟨hp,_,_,hk⟩ := (H.gain hm hs hu.2.le hu.1
    (fun w h => ho w ⟨h.1,h.2.trans hu.2⟩) hi).1
  have hc := (factors M (H.free u (onI hw)) (ho u hu).1 (ho u hu).2).2.2
  have hr := neg_pos.mp hp
  have hprod := mul_neg_of_neg_of_pos hr (show 0 < K σ (q u) (v u) by linarith)
  simp only [Pi.div_apply,Pi.neg_apply]
  rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos (pos u hw)),neg_sq]
  linarith only [cross σ (q u) (v u),hprod,mul_pos hc (sq_pos_of_pos (pos u hw))]

end ThreeBody.Release.Planar

end
end

/-! # Energy bounds once the order and one nonzero momentum are known -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t δ : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Metric

def allForces (M : Masses) := M.G*M.m₁*M.m₂+M.G*M.m₂*M.m₃+M.G*M.m₁*M.m₃
def leastMass (M : Masses) := min M.m₁ (min M.m₂ M.m₃)

lemma all_pos (M : Masses) : 0 < allForces M := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold allForces
  positivity

lemma least_pos (M : Masses) : 0 < leastMass M :=
  lt_min M.h₁ (lt_min M.h₂ M.h₃)

lemma binding_upper (M : Masses) (hq : triangle Q) (ha : d23 Q ≤ d12 Q)
    (hb : d23 Q ≤ d13 Q) : M.binding Q ≤ allForces M / ‖rightGap Q‖ := by
  obtain ⟨_,hp,_⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hg := M.grav
  have hx : ‖rightGap Q‖ ≤ ‖Q.2.1-Q.1‖ := le_of_sq_le_sq ha (norm_nonneg _)
  have hy : ‖rightGap Q‖ ≤ ‖Q.2.2-Q.1‖ := le_of_sq_le_sq hb (norm_nonneg _)
  rw [Masses.binding,allForces,add_div,add_div]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) hp hx) le_rfl)
    (div_le_div_of_nonneg_left (by positivity) hp hy)

theorem speed_limit (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    M.kinetic (v t) * ‖rightGap (q t)‖ ≤ 2 * allForces M := by
  have hx : 0 < ‖rightGap (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hb' := binding_upper M (H.rank t ht) ha hb
  rw [← le_div_iff₀ hx,mul_div_assoc]
  exact (H.energy_bound ht).trans (mul_le_mul_of_nonneg_left hb' (by norm_num))

/-- The reduced mass of the pair on the shortest side. -/
def pairWeight (M : Masses) := M.m₂*M.m₃/(M.m₂ + M.m₃)
def clearance (M : Masses) (j : ℝ) := pairWeight M*j^2/(2*allForces M)

lemma weight_pos (M : Masses) : 0 < pairWeight M :=
  div_pos (mul_pos M.h₂ M.h₃) (add_pos M.h₂ M.h₃)

lemma clearance_pos (M : Masses) {j : ℝ} (hj : j ≠ 0) : 0 < clearance M j :=
  div_pos (mul_pos (weight_pos M) (sq_pos_of_ne_zero hj)) (mul_pos (by norm_num) (all_pos M))

lemma pair_lower (M : Masses) (V : Bodies E) : pairWeight M * ‖rightGap V‖^2 ≤ M.kinetic V := by
  have h := sq_nonneg ‖M.m₂ • V.2.1 + M.m₃ • V.2.2‖
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_comm V.2.2] at h
  rw [pairWeight,div_mul_eq_mul_div,div_le_iff₀ (add_pos M.h₂ M.h₃),rightGap,norm_sub_sq_real,Masses.kinetic]
  linarith only [h,mul_nonneg (mul_nonneg M.h₁.le (sq_nonneg ‖V.1‖)) (add_pos M.h₂ M.h₃).le]

omit [InnerProductSpace ℝ E] in
lemma speed_lower (M : Masses) (V : Bodies E) :
    leastMass M * ‖V‖^2 ≤ M.kinetic V := by
  have positive := (least_pos M).le
  have hm : leastMass M ≤ M.m₂ ∧ leastMass M ≤ M.m₃ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  rw [Prod.norm_def,Prod.norm_def,
    max_pow_of_nonneg (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)),
    max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _), mul_max_of_nonneg _ _ positive,
    mul_max_of_nonneg _ _ positive, Masses.kinetic,add_assoc]
  have ha := mul_nonneg M.h₁.le (sq_nonneg ‖V.1‖)
  have hb := mul_nonneg M.h₂.le (sq_nonneg ‖V.2.1‖)
  have hc := mul_nonneg M.h₃.le (sq_nonneg ‖V.2.2‖)
  apply max_le ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (add_nonneg hb hc)))
  apply le_trans _ (le_add_of_nonneg_left ha)
  exact max_le ((mul_le_mul_of_nonneg_right hm.1 (sq_nonneg _)).trans (le_add_of_nonneg_right hc))
    ((mul_le_mul_of_nonneg_right hm.2 (sq_nonneg _)).trans (le_add_of_nonneg_left hb))

def vmax (M : Masses) (δ : ℝ) := √(2*allForces M/(leastMass M*δ))

lemma velocity_bound (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (hδ : 0 < δ) (hs : δ ≤ ‖rightGap (q t)‖)
    (ha : d23 (q t) < d12 (q t)) (hb : d12 (q t) < d13 (q t)) :
    ‖v t‖ ≤ vmax M δ := by
  have hp := least_pos M
  rw [vmax,Real.le_sqrt (norm_nonneg _) (by have := all_pos M;positivity),
    le_div_iff₀ (mul_pos hp hδ)]
  calc
    _ = leastMass M*‖v t‖^2*δ := by ring
    _ ≤ M.kinetic (v t) * ‖rightGap (q t)‖ :=
      mul_le_mul (speed_lower M (v t)) hs hδ.le
        ((mul_nonneg hp.le (sq_nonneg _)).trans (speed_lower M (v t)))
    _ ≤ _ := speed_limit H ht ha.le (ha.trans hb).le

lemma travel (H : Drop M T q v) {k : ℝ} (hr : r ∈ Icc 0 T)
    (hv : ∀ t ∈ Icc r T, ‖v t‖ ≤ k) : ‖q T-q r‖ ≤ k*(T-r) := by
  have hd (s : ℝ) (hs : s ∈ Icc r T) := H.speed s ⟨hr.1.trans hs.1,hs.2⟩
  exact norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => hv s (Ico_subset_Icc_self hs)) T (right_mem_Icc.mpr hr.2)

def safeSet (E : Type*) [NormedAddCommGroup E] (δ R : ℝ) : Set (State E) :=
  closedBall (0:State E) R ∩ ({z | δ ≤ ‖z.1.2.1-z.1.1‖} ∩
    ({z | δ ≤ ‖z.1.2.2-z.1.2.1‖} ∩ {z | δ ≤ ‖z.1.2.2-z.1.1‖}))

omit [InnerProductSpace ℝ E] in
lemma safe_compact [ProperSpace E] (δ R : ℝ) : IsCompact (safeSet E δ R) := by
  refine (isCompact_closedBall _ _).inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;>
    exact isClosed_le continuous_const (by fun_prop)

omit [InnerProductSpace ℝ E] in
lemma safe_regular {R : ℝ} (hδ : 0 < δ) {z : State E} (hz : z ∈ safeSet E δ R) :
    Sundman.ordinary z.1 := by
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  exact ⟨hδ.trans_le hz.2.1,hδ.trans_le hz.2.2.1,hδ.trans_le hz.2.2.2⟩

variable {z : ℝ → State E}

open Scalene (Plane)
variable {q v : ℝ → Bodies Plane} {σ s : ℝ}

theorem clearance_bound (H : Drop M T q v) (hσ : σ ^ 2 = 1) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    clearance M (P σ (q t) (v t)) ≤ ‖rightGap (q t)‖ := by
  have hp : 0 < ‖rightGap (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hk := speed_limit H ht ha hb
  rw [clearance,div_le_iff₀ (mul_pos (by norm_num) (all_pos M))]
  calc
    _ ≤ pairWeight M*(‖rightGap (q t)‖^2 * ‖rightGap (v t)‖^2) := by
      rw [P,det_sq hσ]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (weight_pos M).le
    _ = ‖rightGap (q t)‖*(pairWeight M * ‖rightGap (v t)‖^2 * ‖rightGap (q t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pair_lower M (v t)) hp.le).trans hk) hp.le

/-! ## Extending the motion inside a compact collision-free set -/

/-- All the inequalities needed to finish a drop hold strictly at one time. -/
def strict (σ : ℝ) (Q V : Bodies Plane) :=
  sorted Q ∧ inward σ Q V ∧ 0 < closing σ Q V

lemma arc (H : Drop M T q v) (hS : ∀ u ∈ Icc 0 T, 0 < S σ (q u)) :
    Arc M σ T q v :=
  ⟨fun u hu => Sundman.ordinary_triangle M (H.rank u hu), H.speed, H.newton,
    fun u hu => hS u (Ico_subset_Icc_self hu)⟩

lemma separation (H : Drop M T q v) (hσ : σ^2 = 1) (hm : heavy M)
    (L : Arc M σ T q v) (hs : 0 ≤ s) (hc : strict σ (q s) (v s)) (ht : t ∈ Icc s T) :
    clearance M (P σ (q s) (v s)) ≤ ‖rightGap (q t)‖ ∧
    d23 (q t) < d12 (q t) ∧ d12 (q t) < d13 (q t) := by
  have keep := L.keep hm hs hc.1 (.inr hc.2.1)
  have ho := keep t ht
  have ha := B_pos.mp ho.2
  have hb := A_pos.mp ho.1
  refine ⟨?_,ha,hb⟩
  apply le_trans _ (clearance_bound H hσ ⟨hs.trans ht.1,ht.2⟩ ha.le (ha.trans hb).le)
  rcases ht.1.eq_or_lt with eq|st
  · rw [eq]
  have hj := (L.gain hm hs ht.2 st
    (fun u hu => keep u ⟨hu.1.le,hu.2.le.trans ht.2⟩) (.inr hc.2.1)).2
  unfold clearance
  apply div_le_div_of_nonneg_right _ (mul_pos (by norm_num) (all_pos M)).le
  apply mul_le_mul_of_nonneg_left _ (weight_pos M).le
  simpa only [neg_sq] using pow_le_pow_left₀ hc.2.1.1.le hj.le 2

def cap (M : Masses) (σ : ℝ) (Q V : Bodies Plane) :=
  let k := vmax M (clearance M (P σ Q V))
  max (‖Q‖ + k*(closing σ Q V)⁻¹) k

lemma bound (H : Drop M T q v) (hσ : σ^2 = 1) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 T, 0 < S σ (q u)) (hs : s ∈ Icc 0 T)
    (hc : strict σ (q s) (v s)) :
    T ≤ s+(closing σ (q s) (v s))⁻¹ ∧
    (q T,v T) ∈ safeSet Plane (clearance M (P σ (q s) (v s))) (cap M σ (q s) (v s)) := by
  have L := arc H hS
  have hd : T ≤ s+(closing σ (q s) (v s))⁻¹ := by
    rcases hs.2.eq_or_lt with eq|lt
    · exact eq.ge.trans (le_add_of_nonneg_right (inv_pos.mpr hc.2.2).le)
    have keep := L.keep hm hs.1 hc.1 (.inr hc.2.1)
    exact ((L.time hm hs.1 lt (hS T ⟨hs.1.trans hs.2,le_rfl⟩) (.inr hc.2.1)
      (fun u hu => keep u (Ioo_subset_Icc_self hu))).2 hc.2.2).le
  have hδ := clearance_pos M (neg_pos.mp hc.2.1.1).ne
  let k := vmax M (clearance M (P σ (q s) (v s)))
  have hv (u : ℝ) (hu : u ∈ Icc s T) : ‖v u‖ ≤ k := by
    obtain ⟨hl,ha,hb⟩ := separation H hσ hm L hs.1 hc hu
    exact velocity_bound H ⟨hs.1.trans hu.1,hu.2⟩ hδ hl ha hb
  have ht := right_mem_Icc.mpr hs.2
  obtain ⟨hl,ha,hb⟩ := separation H hσ hm L hs.1 hc ht
  refine ⟨hd,?_,hl.trans (le_of_sq_le_sq ha.le (norm_nonneg _)),hl,
      hl.trans (le_of_sq_le_sq (ha.trans hb).le (norm_nonneg _))⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def]
  apply max_le_max _ (hv T ht)
  have hh := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hd) (show 0 ≤ k from sqrt_nonneg _)
  change ‖q T‖ ≤ ‖q s‖ + k * _
  linarith only [hh,travel H hs hv,norm_le_norm_sub_add (q T) (q s)]

def signed (σ : ℝ) (z : State Plane) := S σ z.1

theorem reaches (H : Drop M s q v) (hσ : σ^2 = 1) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 s, 0 < S σ (q u)) (hc : strict σ (q s) (v s)) :
    ∃ T z, Reaches (field M) (signed σ) regular s (phase q v) T z := by
  have hp := clearance_pos M (neg_pos.mp hc.2.1.1).ne
  have cont : Continuous (signed σ) := by unfold signed S det leftGap rightGap;fun_prop
  have own : Extension (field M) (signed σ) s (phase q v) s (phase q v) :=
    ⟨le_rfl,fun _ _ => rfl,hS,fun u hu => (H.speed u hu).prodMk (H.newton u hu)⟩
  refine regular_exit H.time.le cont
    (fun _ h => Sundman.ordinary_triangle M (oriented hσ h)) own
    (safe_compact (clearance M (P σ (q s) (v s))) (cap M σ (q s) (v s)))
    (L := s + (closing σ (q s) (v s))⁻¹) ?_
    (fun _ hz => field_regular M (safe_regular hp hz))
    (fun _ hz => regular_near (safe_regular hp hz))
  intro T z G
  have h₀ := G.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z s = (q s,v s) := G.agrees (right_mem_Icc.mpr H.time.le)
  have hh : Drop M T (fun u => (z u).1) (fun u => (z u).2) :=
    ⟨H.time.trans_le G.length,(congrArg Prod.snd h₀).trans H.rest,
      fun u hu => oriented hσ (G.positive u hu),
      fun u hu => (G.motion u hu).fst,fun u hu => (G.motion u hu).snd⟩
  have hb := bound hh hσ hm G.positive ⟨H.time.le,G.length⟩ (by rw [h₁];exact hc)
  rw [h₁] at hb
  exact hb

end ThreeBody.Release.Planar

end
end

/-! # What the launch inequalities imply -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

def ordered (M : Masses) (X : Bodies Plane) :=
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

lemma compare {X Y : Bodies Plane} (x : sorted X) (y : sorted Y) : SameOrder X Y := by
  have step {Z : Bodies Plane} (z : sorted Z) :=
    (B_pos.mp z.2).trans (A_pos.mp z.1)
  exact ⟨mul_pos_of_neg_of_neg (neg_pos.mp x.1) (neg_pos.mp y.1),
    mul_pos_of_neg_of_neg (sub_neg.mpr (B_pos.mp x.2)) (sub_neg.mpr (B_pos.mp y.2)),
    mul_pos (sub_pos.mpr (step x)) (sub_pos.mpr (step y))⟩

theorem finish (H : Drop M s q v) (hσ : σ^2 = 1) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 s, 0 < S σ (q u)) (hc : strict σ (q s) (v s)) :
    Lands M (q 0) ∧ (sorted (q 0) → ordered M (q 0)) := by
  obtain ⟨T,z,L⟩ := reaches H hσ hm hS hc
  let p := fun t => (z t).1
  let w := fun t => (z t).2
  have h₀ : z 0 = (q 0,v 0) := L.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z s = (q s,v s) := L.agrees (right_mem_Icc.mpr H.time.le)
  have hp : p 0 = q 0 := congrArg Prod.fst h₀
  have ha : Arc M σ T p w :=
    ⟨L.ordinary,fun u hu => (L.motion u hu).fst,fun u hu => (L.motion u hu).snd,L.positive⟩
  have he : FirstLine M T p w := by
    refine ⟨H.time.trans L.length,(congrArg Prod.snd h₀).trans H.rest,L.ordinary,
      ha.speed,ha.newton,fun u hu => oriented hσ (ha.positive u hu),?_⟩
    rw [← square hσ,show S σ (p T) = 0 from L.finish]
    norm_num
  constructor
  · have hd : strict σ (p s) (w s) := by unfold p w; rw [h₁];exact hc
    have hs := ha.keep hm H.time.le hd.1 (.inr hd.2.1) T (right_mem_Icc.mpr L.length.le)
    have h := A_pos.mp hs.1
    exact ⟨T,p,w,hp,he,middle_of_largest (he.ordinary T (right_mem_Icc.mpr he.time.le))
      he.finish h.le ((B_pos.mp hs.2).trans h).le⟩
  intro ho
  exact ⟨T,p,w,hp,he,fun t ht => compare ho
    (ha.keep hm le_rfl (hp.symm ▸ ho) (.inl he.rest) t ht)⟩

lemma commit (H : Drop M T q v) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 T, 0 < S σ (q u))
    (ho : ∀ t ∈ Ioc 0 T, sorted (q t)) : strict σ (q T) (v T) := by
  have L := arc H hS
  have h := fun t (ht : t ∈ Ioo 0 T) => ho t (Ioo_subset_Ioc_self ht)
  have grow := (L.time hm le_rfl H.time (hS T (right_mem_Icc.mpr H.time.le))
    (.inl H.rest) h).1
  have zero : closing σ (q 0) (v 0) = 0 := by simp [H.rest,closing,R,rightGap,det]
  exact ⟨ho T (right_mem_Ioc.mpr H.time),(L.gain hm le_rfl le_rfl H.time h (.inl H.rest)).1,
    zero ▸ grow⟩

/-- If a largest mass lies opposite the intermediate side, there is
a first ordinary alignment and the entire strict side order persists. -/
theorem launch (M : Masses) (hQ : triangle Q) (hm : heavy M) (ho : sorted Q) :
    ordered M Q := by
  obtain ⟨σ,hσ,hs⟩ := orientation hQ
  let p := fun z : State Plane => 0 < S σ z.1
  have near : ∀ᶠ z in 𝓝 (Q,(0 : Bodies Plane)), p z :=
    (show Continuous (signed σ) by unfold signed S det leftGap rightGap;fun_prop).continuousAt.eventually
      (lt_mem_nhds hs)
  obtain ⟨T,hT,f,_,hf⟩ := continuous_release M hQ near
  obtain ⟨he,H,hS⟩ := hf.self_of_nhds
  have hi := (arc H hS).keep hm le_rfl (by rw [he];exact ho) (.inl H.rest)
  have hc := commit H hm hS fun t ht => hi t (Ioc_subset_Icc_self ht)
  rw [← he] at ho ⊢
  exact (finish H hσ hm hS hc).2 ho

/-! ## A small change of the apex -/

lemma strict_near (z : State Plane) (hS : 0 < S σ z.1) (h : strict σ z.1 z.2) :
    ∀ᶠ y in 𝓝 z, strict σ y.1 y.2 := by
  have pos {f : State Plane → ℝ} (a : 0 < f z) (hc : ContinuousAt f z) :
      ∀ᶠ y in 𝓝 z, 0 < f y := hc.eventually (lt_mem_nhds a)
  obtain ⟨⟨ha,hb⟩,⟨hp,hj,hk,hr⟩,hc⟩ := h
  have ht : ContinuousAt (fun y : State Plane => closing σ y.1 y.2) z := by
    unfold closing
    exact ContinuousAt.div (by unfold R leftGap rightGap det;fun_prop)
      (by unfold S leftGap rightGap det;fun_prop) hS.ne'
  simp only [strict,sorted,inward,eventually_and]
  refine ⟨⟨pos ha ?_,pos hb ?_⟩,⟨pos hp ?_,pos hj ?_,pos hk ?_,pos hr ?_⟩,pos hc ht⟩
  all_goals simp only [A,B,gap,d12,d13,J,K,P,cycle,leftGap,rightGap,det]; fun_prop

lemma break_tie (hq : triangle Q) (he : gap Q = 0) (hb : d23 Q < d12 Q)
    (hm : M.m₂ < M.m₃) : curvature M Q 0 < 0 := by
  obtain ⟨ha,hb',hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have eq : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖ :=
    le_antisymm (le_of_sq_le_sq (sub_eq_zero.mp he).le hc.le)
      (le_of_sq_le_sq (sub_eq_zero.mp he).ge ha.le)
  have lt := lt_of_pow_lt_pow_left₀ 2 ha.le hb
  rw [equal_arms M eq]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos M.grav (sub_pos.mpr hm)) (sq_pos_of_pos hb'))
    (sub_neg.mpr ((inv_lt_inv₀ (pow_pos ha 3) (pow_pos hb' 3)).mpr
      (pow_lt_pow_left₀ lt hb'.le (by decide))))

lemma departure (H : Drop M T q v) (he : gap (q 0) = 0)
    (hc : ∀ t ∈ Icc 0 T, curvature M (q t) (v t) < 0) (ht : t ∈ Ioc 0 T) :
    0 < A (q t) := by
  have hr (u : ℝ) (hu : u ∈ Ioo 0 t) : 0 < -rate (q u) (v u) := by
    have h : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right (hu.2.le.trans ht.2)
    have hw := grow hu.1 (fun w hw => (H.rate_deriv (h hw)).neg)
      (fun w hw => neg_pos.mpr (hc w (h (Ioo_subset_Icc_self hw))))
    simpa only [Pi.neg_apply,H.rest,rate_rest,neg_zero] using hw
  have h := grow ht.1 (fun u hu => A_deriv (H.speed u ⟨hu.1,hu.2.trans ht.2⟩)) hr
  simpa only [A,he,neg_zero] using h

def early (M : Masses) (σ : ℝ) (z : State Plane) :=
  0 < S σ z.1 ∧ 0 < B z.1 ∧ curvature M z.1 z.2 < 0

lemma rest_near (hq : triangle Q) (he : gap Q = 0) (hb : d23 Q < d12 Q)
    (h₂ : M.m₂ < M.m₃) (h₀ : 0 < S σ Q) : ∀ᶠ z in 𝓝 (Q,0), early M σ z := by
  have hs : Continuous (signed σ) := by unfold signed S leftGap rightGap det;fun_prop
  have hB : Continuous (fun z : State Plane => B z.1) := by unfold B gap d12 d13 cycle; fun_prop
  have a : ∀ᶠ z : State Plane in 𝓝 (Q,0), 0 < signed σ z :=
      hs.continuousAt.eventually (lt_mem_nhds h₀)
  have b : ∀ᶠ z : State Plane in 𝓝 (Q,0), 0 < B z.1 :=
      hB.continuousAt.eventually (lt_mem_nhds (B_pos.mpr hb))
  have c : ∀ᶠ z : State Plane in 𝓝 (Q,0), curvature M z.1 z.2 < 0 :=
    (curvature_cont M hq 0).eventually (gt_mem_nhds (break_tie hq he hb h₂))
  exact a.and (b.and c)

lemma at_time (H : Drop M T q v) (he : gap (q 0) = 0)
    (hm : heavy M) (hu : ∀ u ∈ Icc 0 T, early M σ (q u,v u)) :
    strict σ (q T) (v T) := by
  refine commit H hm (fun u h => (hu u h).1) ?_
  intro u h
  exact ⟨departure H he (fun w hw => (hu w hw).2.2) h,(hu u (Ioc_subset_Icc_self h)).2.1⟩

theorem neighborhood (hq : triangle Q) (he : gap Q = 0) (hb : d23 Q < d12 Q)
    (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃) : ∀ᶠ X in 𝓝 Q, Lands M X := by
  obtain ⟨σ,hσ,h₀⟩ := orientation hq
  have hm : heavy M := ⟨h₁,h₂.le⟩
  obtain ⟨T,hT,f,hf,h⟩ := continuous_release M hq (rest_near hq he hb h₂ h₀)
  obtain ⟨eq,H,hu⟩ := h.self_of_nhds
  have ha := at_time (σ := σ) H (by rw [eq];exact he) hm hu
  have near := strict_near (σ := σ) (f Q T) ((hu T (right_mem_Icc.mpr hT.le)).1) ha
  have close : ∀ᶠ X in 𝓝 Q, strict σ (f X T).1 (f X T).2 := hf.eventually near
  filter_upwards [h,close] with X hx hw
  rw [← hx.1]
  exact (finish hx.2.1 hσ hm (fun u hh => (hx.2.2 u hh).1) hw).1

end ThreeBody.Release.Planar

end
end

/-! # An open set of reversals above a mass-independent height -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Scalene (Plane xy)

def tent (a h : ℝ) : Bodies Plane := (xy 0 h,xy (-a) 0,xy a 0)

def Upset (M : Masses) (X : Bodies E) :=
  d23 X < d13 X ∧ d13 X < d12 X ∧ Lands M X

omit [InnerProductSpace ℝ E] in
lemma short_near (h : d23 Q < d13 Q) : ∀ᶠ X in 𝓝 Q, d23 X < d13 X := by
  have hd : Continuous (d23 (E := E)) := by unfold d23;fun_prop
  have he : Continuous (d13 (E := E)) := by unfold d13;fun_prop
  exact hd.continuousAt.eventually_lt he.continuousAt h

/-- Moving the apex slightly toward the heavier body makes side 1–2
longest initially. At the first lineup, body 2 is in the middle. -/
theorem Planar.upset_near {Q : Bodies Plane} (hq : triangle Q) (he : gap Q = 0)
    (hg : d23 Q < d12 Q) (h₁ : M.m₁ ≤ M.m₃) (hm : M.m₂ < M.m₃) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift Q (-u)), Upset M X := by
  have h := Planar.neighborhood hq he hg h₁ hm
  have hb : d23 Q < d13 Q := hg.trans_eq (sub_eq_zero.mp he)
  have hw : Tendsto (fun u : ℝ => shift Q (-u)) (𝓝[>] 0) (𝓝 Q) := by
    simpa only [neg_one_mul] using shift_tendsto Q (-1)
  have hd : 0 < d23 Q := pow_pos (Sundman.ordinary_triangle M hq).2.1 _
  filter_upwards [hw.eventually ((short_near hb).and h).eventually_nhds,self_mem_nhdsWithin]
    with u hu hp
  have hh : 0 < gap (shift Q (-u)) := by
    rw [gap_shift,he]
    linarith only [mul_pos (show 0 < u from hp) hd]
  filter_upwards [hu,gap_cont.continuousAt.eventually (lt_mem_nhds hh)] with X hx hX
  exact ⟨hx.1,sub_pos.mp hX,hx.2⟩

lemma tent_lengths (h : ℝ) :
    d12 (tent 1 h) = 1+h^2 ∧ d23 (tent 1 h) = 4 ∧ d13 (tent 1 h) = 1+h^2 := by
  simp only [d12,d23,d13,tent,xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
    Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

/-- The mass restriction fixes the direction of the change in order.
The height threshold is the same for every such mass triple. -/
theorem short_tent {h : ℝ} (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃)
    (hp : 0 < h) (hb : 3 < h^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift (tent 1 h) (-u)), Upset M X := by
  have hq : triangle (tent 1 h) := by
    simp only [triangle,Variational.independent,leftGap,rightGap,tent,xy,
      ← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
    norm_num
    nlinarith
  obtain ⟨ha,hd,hc⟩ := tent_lengths h
  exact Planar.upset_near hq (sub_eq_zero.mpr (ha.trans hc.symm)) (by rw [hd,ha];linarith) h₁ h₂

theorem tall_tent {h : ℝ} (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃)
    (hp : 0 < h) (hb : 1+2*M.m₃/M.m₁ < h^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift (tent 1 h) (-u)), Upset M X := by
  apply short_tent h₁ h₂ hp
  have hh : 2 ≤ 2 * M.m₃ / M.m₁ :=
    (le_div_iff₀ M.h₁).mpr (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  linarith

theorem open_upsets (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃) :
    ∃ X : Bodies Plane, ∀ᶠ Y in 𝓝 X, Upset M Y := by
  obtain ⟨u,hu⟩ := (short_tent h₁ h₂ (h := 2) (by norm_num) (by norm_num)).exists
  exact ⟨_,hu⟩

/-! ## Removing the choice of labels -/
open Planar

lemma SameOrder.rotate {X Y : Bodies Plane} (h : SameOrder X Y) :
    SameOrder (Relabel.cycle X) (Relabel.cycle Y) := by
  obtain ⟨ha,hb,hc⟩ := cycle_sides X
  obtain ⟨hd,he,hf⟩ := cycle_sides Y
  rw [SameOrder,gap,gap,ha,hb,hc,hd,he,hf]
  exact ⟨h.2.1,h.2.2,h.1⟩

lemma SameOrder.swap {X Y : Bodies Plane} (h : SameOrder X Y) :
    SameOrder (Relabel.flip X) (Relabel.flip Y) := by
  obtain ⟨ha,hb,hc⟩ := flip_sides X
  obtain ⟨hd,he,hf⟩ := flip_sides Y
  rw [SameOrder,gap,gap,ha,hb,hc,hd,he,hf]
  have rev {a b c d : ℝ} (hp : 0 < (a-b)*(c-d)) : 0 < (b-a)*(d-c) := by
    rw [← neg_sub a,← neg_sub c,neg_mul_neg]
    exact hp
  exact ⟨rev h.1,rev h.2.2,rev h.2.1⟩

namespace Planar
variable {Q : Bodies Plane}

lemma of_cycle (h : ordered (Relabel.next M) (Relabel.cycle Q)) : ordered M Q := by
  obtain ⟨T,q,v,hq,H,h⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.cycle.cycle,fun t ht => (h t ht).rotate.rotate⟩

lemma of_flip (h : ordered (Relabel.reverse M) (Relabel.flip Q)) : ordered M Q := by
  obtain ⟨T,q,v,hq,H,h⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.reverse,fun t ht => (h t ht).swap⟩

/-- With a shortest side fixed, the two possible orders of the
remaining sides differ by swapping its endpoints. -/
theorem equal_shortest (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (hc : d23 Q < d13 Q)
    (h : d12 Q ≠ d13 Q) : ordered M Q := by
  rcases h.lt_or_gt with ha|ha
  · exact launch M hq ⟨(hm.1.trans hm.2).le,hm.2.le⟩ ⟨A_pos.mpr ha,B_pos.mpr hb⟩
  apply of_flip
  apply launch _ (Relabel.flip_rank hq) ⟨hm.1.le,hm.2.ge⟩
  rw [sorted,A_pos,B_pos,(flip_sides Q).1,(flip_sides Q).2.1,(flip_sides Q).2.2]
  exact ⟨ha,hc⟩

/-- Cycle the labels to make side 23 shortest. -/
theorem equal_through (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (h : scalene Q) : ordered M Q := by
  have rotate {a b c : ℝ} (e : a = b ∧ b = c) : b = c ∧ c = a :=
    ⟨e.2,(e.1.trans e.2).symm⟩
  obtain ⟨ha,hb,hc⟩ := cycle_sides Q
  rcases h.1.lt_or_gt with h₀|h₀
  · rcases h.2.1.lt_or_gt with h₁₂|h₁₂
    · apply of_cycle
      apply of_cycle
      obtain ⟨ha',hb',hc'⟩ := cycle_sides (Relabel.cycle Q)
      apply equal_shortest (M := Relabel.next (Relabel.next M)) (rotate (rotate hm))
        (Relabel.cycle_rank (Relabel.cycle_rank hq)) _ _ (cycle_scalene (cycle_scalene h)).1
      · rwa [hb',hc,ha',hb]
      · rwa [hb',hc,hc',ha]
    exact equal_shortest hm hq h₁₂ (h₁₂.trans h₀) h.1
  rcases h.2.2.lt_or_gt with h₁₃|h₁₃
  · apply of_cycle
    apply equal_shortest (M := Relabel.next M) (rotate hm) (Relabel.cycle_rank hq)
      _ _ (cycle_scalene h).1
    · rwa [hb,ha]
    · rwa [hb,hc]
  exact equal_shortest hm hq (h₁₃.trans h₀) h₁₃ h.1

end Planar

/-! ## The two equivalences -/

def SameLongest (X Y : Bodies E) :=
  (d23 X < d12 X → d13 X < d12 X → d23 Y < d12 Y ∧ d13 Y < d12 Y) ∧
  (d13 X < d23 X → d12 X < d23 X → d13 Y < d23 Y ∧ d12 Y < d23 Y) ∧
  (d12 X < d13 X → d23 X < d13 X → d12 Y < d13 Y ∧ d23 Y < d13 Y)

omit [InnerProductSpace ℝ E] in
lemma SameLongest.cycle {X Y : Bodies E} (h : SameLongest X Y) :
    SameLongest (Relabel.cycle X) (Relabel.cycle Y) := by
  obtain ⟨ha,hb,hc⟩ := cycle_sides X
  obtain ⟨hd,he,hf⟩ := cycle_sides Y
  rw [SameLongest,ha,hb,hc,hd,he,hf]
  exact ⟨h.2.1,h.2.2,h.1⟩

omit [InnerProductSpace ℝ E] in
theorem SameOrder.longest {X Y : Bodies E} (h : SameOrder X Y) : SameLongest X Y := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold gap at ha
  have hp {a b c d : ℝ} (hh : 0 < (a-b)*(c-d)) (hs : b < a) : d < c :=
    sub_pos.mp (pos_of_mul_pos_right hh (sub_pos.mpr hs).le)
  have hn {a b c d : ℝ} (hh : 0 < (a-b)*(c-d)) (hs : a < b) : c < d :=
    sub_neg.mp (neg_of_mul_pos_right hh (sub_neg.mpr hs).le)
  exact ⟨fun hx hy => ⟨hn hb hx,hp ha hy⟩,fun hx hy => ⟨hn hc hx,hp hb hy⟩,
    fun hx hy => ⟨hn ha hx,hp hc hy⟩⟩

/-- This tests only drops that actually reach a collision-free first lineup. -/
def KeepsLongest (M : Masses) := ∀ (T : ℝ) (q v : ℝ → Bodies Plane),
  FirstLine M T q v → scalene (q 0) → SameLongest (q 0) (q T)

def FullOrder (M : Masses) := ∀ X : Bodies Plane, triangle X → scalene X →
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

lemma FullOrder.keeps (h : FullOrder M) : KeepsLongest M := by
  intro T q v H hs
  obtain ⟨r,p,w,hp,G,hu⟩ := h (q 0) (H.rank 0 (left_mem_Ico.mpr H.time)) hs
  obtain ⟨rfl,hq,_⟩ := H.unique G hp.symm
  have ht := right_mem_Icc.mpr H.time.le
  rw [show q T = p T from hq ht]
  exact (hu T ht).longest

theorem KeepsLongest.cycle (h : KeepsLongest M) : KeepsLongest (Relabel.next M) := by
  intro T q v H hs
  exact (h T _ _ H.cycle.cycle (cycle_scalene (cycle_scalene hs))).cycle

theorem Upset.disproves {X : Bodies Plane} (h : Upset M X) : ¬KeepsLongest M := by
  obtain ⟨hb,hc,T,q,v,hq,H,_,he,_⟩ := h
  subst X
  intro h
  have hs : scalene (q 0) := ⟨hc.ne', (hb.trans hc).ne', hb.ne'⟩
  exact he.not_gt ((h _ _ _ H hs).1 (hb.trans hc) hc).2

lemma KeepsLongest.constraint (h : KeepsLongest M) (hm : M.m₁ ≤ M.m₃) : M.m₃ ≤ M.m₂ := by
  by_contra! hn
  obtain ⟨X,hX⟩ := open_upsets hm hn
  exact hX.self_of_nhds.disproves h

theorem keeps_longest_iff (M : Masses) :
    KeepsLongest M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  constructor
  · intro h
    have ha : M.m₁ ≤ M.m₃ → M.m₃ ≤ M.m₂ := h.constraint
    have hb : M.m₂ ≤ M.m₁ → M.m₁ ≤ M.m₃ := h.cycle.constraint
    have hc : M.m₃ ≤ M.m₂ → M.m₂ ≤ M.m₁ := h.cycle.cycle.constraint
    -- At least one weak comparison holds. Each implies the next around the cycle.
    grind
  exact fun hm => FullOrder.keeps fun _ hq hs => equal_through hm hq hs

theorem full_order_iff (M : Masses) : FullOrder M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ :=
  ⟨fun h => (keeps_longest_iff M).mp h.keeps, fun hm _ hq hs => equal_through hm hq hs⟩

end ThreeBody.Release

end
end

/-! # II. Three labelled distances and a single change of frame -/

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

/-! # III. Prescribed positions and initial distance rates -/

/-! # Geometry of the starting configuration -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides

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
  rw [Congruence.last] at hc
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
  have same (i j : Fin 4) := Congruence.difference h i j
  have aa := same 0 0
  have ab := same 0 1
  have bb := same 1 1
  have av := same 2 0
  have bv := same 2 1
  simp [Congruence.vectors,Congruence.entry,hr,real_inner_smul_right] at aa ab bb av bv
  have hq : b Q = r • a Q := by
    apply sub_eq_zero.mp
    rw [← @inner_self_eq_zero ℝ]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (a Q) (b Q)]
    simp only [real_inner_self_eq_norm_sq]
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at bb
    linear_combination -bb - r^2 * aa + 2*r * ab
  rw [hq,real_inner_smul_right] at bv
  unfold Congruence.half at bv
  linarith [congrArg (fun u => r*u) av]

end ThreeBody.Space.Sides

end
end

/-! # A rotation with an optional translation along its axis -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace ThreeBody.Space.Sides.Turn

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
  simp only [rates,Congruence.last,ht,inner_neg_left,inner_neg_right,inner_add_left,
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
    rw [rates,first,second,third,Congruence.last,ht]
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
  · rw [Congruence.last,inner_neg_left,inner_add_left,x,y]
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
  rw [trial,third,Congruence.last P]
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
      simp only [A,B,C,Congruence.last,inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,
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

end ThreeBody.Space.Sides.Turn

end
end

/-! # Exact order for each initial triangle -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides

open ThreeBody.Space.Sides.Turn (Rates Feasible)
open scoped Classical

variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {r : Rates} {n : ℕ}

lemma two (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) :
    Observations 2 f g ↔ rows P V = rows Q W := by
  have hf := dynamics H hp
  have hg := dynamics K hq
  rw [←show Three 2 (observed f) (observed g) ↔ Observations 2 f g from
    ⟨observe hf,convert_obs hf hg⟩,second hf hg,rows_iff,triple_inputs H,triple_inputs K]

theorem line (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) (hc : Collinear P) :
    Observations 2 f g ↔ History D F f g := by
  refine ⟨?_,fun h => h.tests H 2⟩
  intro h
  have hr := (two H K hp hq).mp h
  exact (inputs H K hp hq).mp ⟨hr,.inl (flat_skew hc hr)⟩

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

theorem readings (H : MaximalFlight M P V D f) :
    Turn.rates P V = ((observed f).a.h 0,(observed f).b.h 0,(observed f).c.h 0) := by
  simp only [Turn.rates,observed,record,Edge.row,edge,H.position,H.velocity.deriv]

/-- The radial products used in the order test are directly observable.
Each is the initial length multiplied by its ordinary derivative. -/
theorem measured (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P) :
    Turn.rates P V =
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
  have k := dynamics H hp
  have z := (k.regular 1).1.sizes
  rw [readings H,←H.position]
  exact congrArg₂ Prod.mk (side k.first z.a)
    (congrArg₂ Prod.mk (side k.second z.b) (side k.third z.c))

lemma level_iff (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P) : Level (Turn.rates P V) ↔ EqualRates f := by
  have hf := dynamics H hp
  change _ ↔ deriv (observed f).a.s 0 = deriv (observed f).b.s 0 ∧
    deriv (observed f).b.s 0 = deriv (observed f).c.s 0
  rw [readings H,hf.first.size.eq.eq_of_nhds,hf.second.size.eq.eq_of_nhds,
    hf.third.size.eq.eq_of_nhds]
  simp [Level]

lemma same_first (H : MaximalFlight M P V D f) (K : MaximalFlight M P W F g)
    (hp : Sundman.ordinary P)
    (hr : Turn.rates P V = Turn.rates P W) : Observations 1 f g := by
  rw [readings H,readings K,Prod.mk.injEq,Prod.mk.injEq] at hr
  have p := dynamics H hp
  have q := dynamics K hp
  have e : (observed f).a.s 0 = (observed g).a.s 0 ∧
      (observed f).b.s 0 = (observed g).b.s 0 ∧ (observed f).c.s 0 = (observed g).c.s 0 := by
    simp only [observed,record,Edge.row,edge,H.position,K.position,and_self]
  exact observe p ⟨initial p.first q.first e.1 hr.1,initial p.second q.second e.2.1 hr.2.1,
    initial p.third q.third e.2.2 hr.2.2⟩

lemma equal_initial (H : MaximalFlight M P V D f) (he : Equilateral P) :
    EqualLengths 0 (observed f) := by
  rw [← H.position] at he
  exact ⟨.zero he.1,.zero he.2⟩

lemma equal_through_one (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P)
    (he : Equilateral P) (hl : Level (Turn.rates P V)) :
    EqualLengths 1 (observed f) := by
  rw [readings H] at hl
  have e := equal_initial H he
  have p := dynamics H hp
  exact ⟨initial p.first p.second e.ab.value hl.1,initial p.second p.third e.bc.value hl.2⟩

/-- A full answer for every pair of solutions. The position and the
velocity of the second solution need not be known. -/
theorem enough (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) :
    Observations (order P (Turn.rates P V)) f g ↔ History D F f g := by
  unfold order
  split_ifs with h e r
  · exact line H K hp hq h
  · exact five H K hp hq
  · exact four H K hp hq (mt (level_iff H hp).mpr r)
  · exact three H K hp hq e

/-- The only competitor positions used in the sharpness proof are P itself. -/
lemma until_last (hn : ¬Collinear P) (H : MaximalFlight M P V D f) (K : MaximalFlight M P W F g)
    (hp : Sundman.ordinary P)
    (hr : rows P V = rows P W) :
    Observations (order P (Turn.rates P V)-1) f g := by
  have more (j : ℕ) (e : EqualLengths j (observed f)) : Observations (j+3) f g := by
    have hf := dynamics H hp
    apply observe hf
    exact (compare_orders hf (dynamics K hp)).mpr
      ⟨rows_iff.mpr (by rw [triple_inputs H,triple_inputs K,hr]),.inr e⟩
  rw [order,ite_eq_right hn]
  split_ifs with he hl
  · exact more 1 (equal_through_one H hp he hl)
  · exact more 0 (equal_initial H he)
  · exact (two H K hp hp).mpr hr

end ThreeBody.Space.Sides
end
end

/-! # Sharpness for prescribed positions and rates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides
open ThreeBody.Space.Sides.Turn (Rates Feasible)

/-- Only the first solution must start at the prescribed data.
The competing triangle can be arbitrary. -/
def Determines (M : Masses) (P : Triple3) (r : Rates) (n : ℕ) :=
  ∀ ⦃V Q W D F f g⦄, MaximalFlight M P V D f → MaximalFlight M Q W F g → Sundman.ordinary Q →
    Turn.rates P V = r → Observations n f g → History D F f g

end ThreeBody.Space.Sides
end
end

/-!
# A sufficient speed for complete separation

Let d be less than half the shortest initial distance. Inside the region
where all separations exceed d (1 + t), the acceleration of each body
is at most A / (1 + t)² with A = G (m₁ + m₂ + m₃) / d². The total error
in any free relative position is therefore at most 2 A t. A transverse
speed large enough to leave this margin prevents a first exit.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Scatter

open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d t T : ℝ} {X U : E}

def gap (P : Triple3) := min ‖a P‖ (min ‖b P‖ ‖c P‖)

lemma positive (P : Triple3) : 0 < gap P ↔ Sundman.ordinary P := by
  simp only [gap,lt_min_iff,norm_pos_iff,ordinary_edges,a,b,c]

lemma continuous_gap : Continuous gap := by
  unfold gap a b c
  fun_prop

def cost (M : Masses) (d : ℝ) := M.G * (M.total * (1 / d^2))

lemma nonneg (M : Masses) (d : ℝ) : 0 ≤ cost M d :=
  mul_nonneg M.grav.le (mul_nonneg M.total_pos.le (by positivity))

lemma pull_le {r : ℝ} (hr : 0 < r) (h : r ≤ ‖X‖) :
    ‖pull X‖ ≤ 1/r^2 := by
  have hx := hr.trans_le h
  rw [pull,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ = 1/‖X‖^2 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le h 2)

/-- One bound for all three components, with the maximum norm on triples. -/
lemma force (M : Masses) (hr : 0 < d) (h : d ≤ gap P) :
    ‖M.accel P‖ ≤ cost M d := by
  obtain ⟨u,v,w⟩ := le_min_iff.mp h |>.imp_right le_min_iff.mp
  unfold a at u
  unfold b at v
  unfold c at w
  rw [norm_sub_rev] at w
  have A := pull_le hr u
  have B := pull_le hr v
  have C := pull_le hr w
  simp only [Masses.accel,Prod.norm_def,max_le_iff,cost,norm_smul,Real.norm_eq_abs,
    abs_of_pos M.grav]
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have bound := show (0:ℝ) ≤ 1/d^2 by positivity
  refine ⟨mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le⟩
  all_goals
    simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,
      Masses.total]
    nlinarith only [mul_nonneg h₁.le bound,mul_nonneg h₂.le bound,mul_nonneg h₃.le bound,
      mul_le_mul_of_nonneg_left A h₁.le,mul_le_mul_of_nonneg_left A h₂.le,
      mul_le_mul_of_nonneg_left B h₂.le,mul_le_mul_of_nonneg_left B h₃.le,
      mul_le_mul_of_nonneg_left C h₁.le,mul_le_mul_of_nonneg_left C h₃.le]

/-- With the radial product fixed, this is a lower bound on relative speed. -/
def Fast (M : Masses) (d : ℝ) (X U : E) : Prop :=
  2*d < ‖X‖ ∧ 2*(d+2*cost M d)^2 + (⟪X,U⟫/d)^2 ≤ ‖U‖^2

structure Swift (M : Masses) (d : ℝ) (P V : Triple3) : Prop where
  pos : 0 < d
  first : Fast M d (a P) (a V)
  second : Fast M d (b P) (b V)
  third : Fast M d (c P) (c V)

lemma Fast.neg (h : Fast M d X U) : Fast M d X (-U) := by
  simpa only [Fast,norm_neg,inner_neg_right,neg_div,neg_sq] using h

lemma Swift.neg (h : Swift M d P V) : Swift M d P (-V) := by
  have reverse {x y : E} : -x - -y = -(x-y) := by abel
  refine ⟨h.pos,?_,?_,?_⟩
  · simpa only [a,Prod.fst_neg,Prod.snd_neg,reverse] using h.first.neg
  · simpa only [b,Prod.fst_neg,Prod.snd_neg,reverse] using h.second.neg
  · simpa only [c,Prod.fst_neg,Prod.snd_neg,reverse] using h.third.neg

lemma Fast.free (hp : 0 < d) (h : Fast M d X U) (t : ℝ) :
    d*(1+t)+2*(cost M d*t) < ‖X+t • U‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have h₀ := pow_lt_pow_left₀ h.1 (by positivity) (show 2 ≠ 0 by decide)
  have h₁ := mul_le_mul_of_nonneg_left h.2 (sq_nonneg t)
  have h₂ := sq_nonneg (d+t*(⟪X,U⟫/d))
  have hr : d*(⟪X,U⟫/d) = ⟪X,U⟫ := mul_div_cancel₀ _ hp.ne'
  linear_combination h₀ + h₁ + h₂ + sq_nonneg (d-(d+2*cost M d)*t) +
    sq_nonneg d + 2*t*hr

lemma Swift.free (h : Swift M d P V) (t : ℝ) :
    d*(1+t)+2*(cost M d*t) < gap (P+t • V) := by
  have step (x y u v : E) : x+t • u - (y+t • v) = (x-y)+t • (u-v) := by module
  simpa only [gap,lt_min_iff,a,b,c,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    step] using And.intro (h.first.free h.pos t)
      (And.intro (h.second.free h.pos t) (h.third.free h.pos t))

lemma Swift.initial (h : Swift M d P V) : d < gap P := by simpa using h.free 0

lemma nearby (P Q : Triple3) : gap Q ≤ gap P + 2*‖Q-P‖ := by
  have edge {p q u v : E} (x : ‖q-p‖ ≤ ‖Q-P‖) (y : ‖v-u‖ ≤ ‖Q-P‖) :
      ‖q-v‖ ≤ ‖p-u‖ + 2*‖Q-P‖ := by
    have e : q-v = p-u + ((q-p)-(v-u)) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_sub_le _ _).trans (by linarith)))
  have x := norm_fst_le (Q-P)
  have y := (norm_fst_le (Q-P).2).trans (norm_snd_le _)
  have z := (norm_snd_le (Q-P).2).trans (norm_snd_le _)
  unfold gap
  rw [← min_add_add_right,← min_add_add_right]
  exact min_le_min (edge y x) (min_le_min (edge z y) (edge x z))

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## The moving lower bound and continuation -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d t T : ℝ} {z : ℝ → State E}

/-- We do not assume collision avoidance for the finite arc. -/
structure Arc (M : Masses) (P V : Triple3) (T : ℝ) (z : ℝ → State E) : Prop where
  nonneg : 0 ≤ T
  start : z 0 = (P,V)
  law : ∀ u ∈ Icc 0 T, HasDerivAt z (field M (z u)) u

/-- If all gaps exceed d(1+s) up to time t, integrate A/(1+s)² twice. -/
lemma Arc.errors (g : Arc M P V T z) (hd : 0 < d) (ht : t ∈ Icc 0 T)
    (prior : ∀ s ∈ Ico 0 t, d*(1+s) < gap (z s).1) :
    ‖(z t).2 - V‖ ≤ cost M d ∧ ‖(z t).1 - t • V - P‖ ≤ cost M d*t := by
  let A := cost M d
  have body (s) (hs : s ∈ Icc 0 t) := g.law s ⟨hs.1,hs.2.trans ht.2⟩
  have hv (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => (z x).2 - V) (M.accel (z s).1) s :=
    (body s hs).snd.sub_const V
  have major (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => A - A/(1+x)) (A/(1+s)^2) s := by
    have hp : 0 < 1+s := by linarith only [hs.1]
    convert! ((hasDerivAt_const s A).div ((hasDerivAt_id' s).const_add 1) hp.ne').const_sub A using 1
    ring
  have acc (s) (hs : s ∈ Ico 0 t) : ‖M.accel (z s).1‖ ≤ A/(1+s)^2 := by
    have hp : 0 < 1+s := by linarith only [hs.1]
    refine (force M (mul_pos hd hp) (prior s hs).le).trans_eq ?_
    unfold A cost
    rw [mul_pow,← div_div]
    ring
  have v (s) (hs : s ∈ Icc 0 t) : ‖(z s).2 - V‖ ≤ A := by
    refine le_trans ?_ (sub_le_self A (div_nonneg (Scatter.nonneg M d) (show 0 ≤ 1+s by linarith only [hs.1])))
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simp [g.start]) (fun x hx => (major x hx).continuousAt.continuousWithinAt)
      (fun x hx => (major x (Ico_subset_Icc_self hx)).hasDerivWithinAt) acc hs
  refine ⟨v t (right_mem_Icc.mpr ht.1),?_⟩
  have hq (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => (z x).1 - x • V) ((z s).2 - V) s := by
    have h₁ : HasDerivAt (fun x => (z x).1) (z s).2 s := (body s hs).fst
    exact HasDerivAt.sub h₁ (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const V)
  simpa only [g.start,zero_smul,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hq x hx).hasDerivWithinAt)
      (fun x hx => v x (Ico_subset_Icc_self hx)) t (right_mem_Icc.mpr ht.1)

lemma Arc.stays (g : Arc M P V T z) (h : Swift M d P V) (ht : t ∈ Icc 0 T) :
    d*(1+t) < gap (z t).1 := by
  let p (s : ℝ) := gap (z s).1 - d*(1+s)
  have hc : ContinuousOn p (Icc 0 T) := by
    have a : ContinuousOn z (Icc 0 T) := fun s hs => (g.law s hs).continuousAt.continuousWithinAt
    exact (continuous_gap.comp_continuousOn a.fst).sub (by fun_prop)
  by_contra! hn
  obtain ⟨s,hs,he,before⟩ := first_zero hc
    (by simpa only [p,g.start,add_zero,mul_one,sub_pos] using h.initial) ht (sub_nonpos.mpr hn)
  have hx := (g.errors h.pos ⟨hs.1.le,hs.2⟩
    (fun x i => sub_pos.mp (before x i))).2
  have hk := nearby (z s).1 (P+s • V)
  rw [norm_sub_rev] at hk
  rw [sub_sub,add_comm (s • V)] at hx
  exact (h.free s).not_ge (hk.trans
    (add_le_add (sub_eq_zero.mp he).le (mul_le_mul_of_nonneg_left hx (by norm_num))))

lemma Arc.ordinary (g : Arc M P V T z) (h : Swift M d P V) (ht : t ∈ Icc 0 T) :
    Sundman.ordinary (z t).1 :=
  (positive _).mp ((mul_pos h.pos (by linarith only [ht.1])).trans (g.stays h ht))

/-- On a bounded time interval all endpoints lie in one compact set away
from collisions. Local existence there rules out a last continuation time. -/
theorem Swift.through (h : Swift M d P V) (L : ℝ) :
    ∃ t z, Arc M P V t z ∧ L < t := by
  have ho : Sundman.ordinary P := (positive _).mp (h.pos.trans h.initial)
  have start : ∃ t z, Arc M P V t z := by
    obtain ⟨t,ht,hf⟩ := flow_near (field_regular (V := V) M ho)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    obtain ⟨w,hw,hw'⟩ := hf.self_of_nhds
    exact ⟨t,w,ht.le,hw,fun s hs => (hw' s hs).2⟩
  let R := ‖P‖+(|L|+1)*(cost M d+‖V‖)
  let K := closedBall (0 : State E) R ∩ {y | d ≤ gap y.1}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_gap.comp continuous_fst))
  by_contra! done
  refine bounded_extension (L := L) hk start ?_ ?_
  · intro t w g
    have ht := done t w g
    have hend := right_mem_Icc.mpr g.nonneg
    obtain ⟨hv,hq⟩ := g.errors h.pos hend (fun _ hx => g.stays h (Ico_subset_Icc_self hx))
    refine ⟨ht,?_,le_trans ?_ (g.stays h hend).le⟩
    · rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      have ca := nonneg M d
      have hh := mul_le_mul_of_nonneg_right (ht.trans (le_abs_self L))
        (add_nonneg ca (norm_nonneg V))
      have h₁ := (norm_sub_norm_le ((w t).1 - t • V) P).trans hq
      have h₂ := norm_sub_norm_le (w t).1 (t • V)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg g.nonneg] at h₂
      unfold R
      constructor
      · linarith only [hh,h₁,h₂,ca,norm_nonneg V]
      · have hm := mul_nonneg (abs_nonneg L) (add_nonneg ca (norm_nonneg V))
        linarith only [hm,norm_nonneg P,(norm_sub_norm_le _ _).trans hv]
    · nlinarith only [mul_nonneg h.pos.le g.nonneg]
  · intro x hx
    have reg := (positive _).mp (h.pos.trans_le hx.2)
    obtain ⟨s,hs,hf⟩ := flow_near (field_regular (V := x.2) M reg)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    refine ⟨s,hs,?_⟩
    filter_upwards [hf] with y hy
    obtain ⟨u,hu,hu'⟩ := hy
    intro t w g e
    exact Or.inr ⟨splice w u t,add_nonneg g.nonneg hs.le,(before w u g.nonneg).trans g.start,
      fun _ i => splice_derivative i (hu.trans e.symm) g.law (fun v hv => (hu' v hv).2)⟩

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## Two half lines give one solution on the whole real axis -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d : ℝ}

/-- Local uniqueness makes the solution on a longer interval an extension
of every shorter one. No choice of time mesh enters the result. -/
lemma Swift.future (h : Swift M d P V) :
    ∃ y : ℝ → State E, y 0 = (P,V) ∧ ∀ t : ℝ, 0 ≤ t →
      d*(1+t) < gap (y t).1 ∧ HasDerivWithinAt y (field M (y t)) (Ici 0) t := by
  choose T z arc large using h.through
  let y := fun s => z s s
  have match_on (t : ℝ) : EqOn y (z t) (Icc 0 (T t)) := by
    intro u hu
    have left : Icc 0 u ⊆ Icc 0 (T u) := Icc_subset_Icc_right (large u).le
    have right : Icc 0 u ⊆ Icc 0 (T t) := Icc_subset_Icc_right hu.2
    have agree : EqOn (z u) (z t) (Icc 0 u) :=
      unique_regular (F := field M)
        (fun s hs => (arc u).law s (left hs)) (fun s hs => (arc t).law s (right hs))
        (fun _ hs => field_regular M ((arc u).ordinary h (left hs)))
        (fun _ hs => field_regular M ((arc t).ordinary h (right hs)))
        ((arc u).start.trans (arc t).start.symm)
    exact agree (right_mem_Icc.mpr hu.1)
  refine ⟨y,(arc 0).start,fun t ht => ?_⟩
  have ht' : t ∈ Icc 0 (T t) := ⟨ht,(large t).le⟩
  refine ⟨(arc t).stays h ht',?_⟩
  refine ((arc t).law t ht').hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (large t))]
    with u hu hu'
  exact match_on t ⟨hu,hu'⟩

private def backwards (w : ℝ → State E) (t : ℝ) : State E :=
  ((w (-t)).1,-(w (-t)).2)

private lemma reverse_law {w : ℝ → State E} {t : ℝ}
    (h : HasDerivWithinAt w (field M (w (-t))) (Ici 0) (-t)) :
    HasDerivWithinAt (backwards w) (field M (backwards w t)) (Iic 0) t := by
  have neg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Iic 0) t :=
    (hasDerivAt_id' t).neg.hasDerivWithinAt
  have hw := h.scomp t neg (fun u hu => neg_nonneg.mpr hu)
  rw [neg_one_smul] at hw
  have v : HasDerivWithinAt (fun s => (w (-s)).2) (-(M.accel (w (-t)).1)) (Iic 0) t := hw.snd
  have q : HasDerivWithinAt (fun s => (w (-s)).1) (-(w (-t)).2) (Iic 0) t := hw.fst
  have k := v.neg
  rw [neg_neg] at k
  exact q.prodMk k

theorem Swift.whole (h : Swift M d P V) :
    ∃ z : ℝ → State E, z 0 = (P,V) ∧ ∀ t, d*(1+|t|) < gap (z t).1 ∧
      HasDerivAt z (field M (z t)) t := by
  obtain ⟨u,u₀,hu⟩ := h.future
  obtain ⟨w,w₀,hw⟩ := h.neg.future
  let z := fun t : ℝ => if 0 ≤ t then u t else backwards w t
  have a : EqOn z u (Ici 0) := fun _ ht => ite_eq_left ht
  have b : EqOn z (backwards w) (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with e|e
    · subst t; simp only [z,le_refl,ite_true,u₀,backwards,neg_zero,w₀,neg_neg]
    exact ite_eq_right e.not_ge
  have pos (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt z (field M (z t)) (Ici 0) t := by
    rw [a (show t ∈ Ici 0 from ht)]
    exact (hu t ht).2.congr_of_mem (fun _ hu => a hu) ht
  have neg (t : ℝ) (ht : t ≤ 0) :
      HasDerivWithinAt z (field M (z t)) (Iic 0) t := by
    rw [b (show t ∈ Iic 0 from ht)]
    exact (reverse_law (t := t) (hw (-t) (neg_nonneg.mpr ht)).2).congr_of_mem (fun _ hu => b hu) ht
  refine ⟨z,(a self_mem_Ici).trans u₀,fun t => ⟨?_,?_⟩⟩
  · rcases le_total 0 t with e|e
    · rw [abs_of_nonneg e,a (show t ∈ Ici 0 from e)]
      exact (hu t e).1
    rw [abs_of_nonpos e,b (show t ∈ Iic 0 from e)]
    exact (hw (-t) (neg_nonneg.mpr e)).1
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (neg t ht.le).hasDerivAt (ge_mem_nhds ht)
  · subst t
    exact ((neg 0 le_rfl).union (pos 0 le_rfl)).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  exact (pos t ht.le).hasDerivAt (le_mem_nhds ht)

end ThreeBody.Space.Sides.Scatter
end
end

/-!
## A classical solution on the real line is a maximal motion

The comparison motion may include binary encounters. Agreement of position
and velocity is open by ordinary uniqueness. It is closed because a limiting
point of agreement is itself an ordinary configuration.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release
open ThreeBody.Space.Congruence.Twin (centre)

variable {M : Masses} {P V : Triple3} {q v g : ℝ → Triple3} {t e d : ℝ} {D : Set ℝ}

structure Whole (M : Masses) (q v : ℝ → Triple3) : Prop where
  apart : ∀ t, Sundman.ordinary (q t)
  speed : ∀ t, HasDerivAt q (v t) t
  force : ∀ t, HasDerivAt v (M.accel (q t)) t

lemma center_speed (M : Masses) (h : HasDerivAt q V t) :
    HasDerivAt (fun u => M.center (q u)) (M.center V) t :=
  (centre M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma spread_velocity (M : Masses) (V : Triple3) :
    M.spread V = M.kinetic V - M.total * ‖M.center V‖^2 := by
  simp only [Masses.spread,Masses.relative,Masses.center,Masses.kinetic,
    ← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_right,
    real_inner_smul_right,real_inner_comm]
  have ht := M.total_pos
  field_simp
  unfold Masses.total
  ring

lemma spread_pos (M : Masses) (h : Sundman.ordinary P) : 0 < M.spread P := by
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have ht := M.total_pos
  have ha := h.1
  unfold leftGap at ha
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  positivity

lemma Whole.energy (h : Whole M q v) (t : ℝ) :
    M.energyOf (q t) (v t) = M.energyOf (q 0) (v 0) := by
  have center (s : ℝ) : HasDerivAt (fun u => M.center (v u)) 0 s := by
    have he : M.center (M.accel (q s)) = 0 := by
      unfold Masses.center Masses.accel
      module
    rw [← he]
    exact center_speed M (h.force s)
  have hc := is_const_of_deriv_eq_zero (fun u => (center u).differentiableAt)
    (fun u => (center u).deriv) t 0
  have work (s) := Masses.rest_work (h.speed s) (h.force s) (h.apart s)
  have hw := is_const_of_deriv_eq_zero (fun u => (work u).differentiableAt)
    (fun u => (work u).deriv) t 0
  rw [Masses.energyOf,Masses.energyOf,spread_velocity,spread_velocity,hc]
  linarith only [hw]

lemma Whole.physical (h : Whole M q v) (t : ℝ) :
    Physical M (M.energyOf (q 0) (v 0)) q t := by
  have hd : deriv q = v := funext fun x => (h.speed x).deriv
  have ho := (ordinary_edges _).mp (h.apart t)
  refine ⟨spread_pos M (h.apart t),(h.speed t).continuousAt,
    (center_speed M (h.speed t)).differentiableAt,?_,?_,?_,?_⟩
  · intro _
    rw [hd]
    exact ⟨h.energy t,(h.speed t).differentiableAt,h.force t⟩
  · exact fun e => (ho.1 (sub_eq_zero.mpr e.symm)).elim
  · exact fun e => (ho.2.1 (sub_eq_zero.mpr e.symm)).elim
  · exact fun e => (ho.2.2 (sub_eq_zero.mpr e.symm)).elim

lemma Whole.same_near (h : Whole M q v) (k : Flight M e D g) (ht : t ∈ D)
    (hp : q t = g t) (hv : v t = deriv g t) : q =ᶠ[𝓝 t] g := by
  let x := fun u => (q u,v u)
  let y := fun u => (g u,deriv g u)
  have match_at : x t = y t := Prod.ext hp hv
  have ordinary := (show Sundman.ordinary (g t) from hp ▸ h.apart t)
  have dx (u : ℝ) : HasDerivAt x (field M (x u)) u := (h.speed u).prodMk (h.force u)
  have dy : ∀ᶠ u in 𝓝 t, HasDerivAt y (field M (y u)) u := by
    filter_upwards [k.near ht,Signal.regular_near (k.laws t ht) ordinary] with u hu ho
    obtain ⟨_,hq,ha⟩ := hu.regular ho
    exact hq.hasDerivAt.prodMk ha
  obtain ⟨K,U,hu,hK⟩ := (field_regular (V := v t) M (h.apart t)).exists_lipschitzOnWith
  have hy : U ∈ 𝓝 (y t) := match_at ▸ hu
  have eq : x =ᶠ[𝓝 t] y := ODE_solution_unique_of_eventually
    (v := fun _ => field M) (s := fun _ => U) (Eventually.of_forall fun _ => hK)
    (eventually_of_mem ((dx t).continuousAt hu) fun u i => ⟨dx u,i⟩)
    (dy.and (dy.self_of_nhds.continuousAt hy)) match_at
  exact eq.mono fun _ he => congrArg Prod.fst he

private lemma limiting {u w : ℝ → Triple3} (hu : ContinuousAt u t) (hw : ContinuousAt w t)
    (h : ∃ᶠ s in 𝓝 t, u s = w s) : u t = w t := by
  apply sub_eq_zero.mp
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (h.mono fun _ he => sub_eq_zero.mpr he) (hu.sub hw)

lemma Whole.agrees (h : Whole M q v) (k : Flight M e D g)
    (hp : q 0 = g 0) (hv : v 0 = deriv g 0) : EqOn q g D := by
  let A := {t | q =ᶠ[𝓝 t] g}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun t he => eventually_eventually_nhds.mpr he
  have step : closure A ∩ D ⊆ A := by
    rintro t ⟨hc,ht⟩
    have near : ∃ᶠ s in 𝓝 t, q =ᶠ[𝓝 s] g := mem_closure_iff_frequently.mp hc
    have eq := limiting (h.speed t).continuousAt (k.laws t ht).cont
      (near.mono fun _ he => he.self_of_nhds)
    have ha := ((k.laws t ht).regular (eq ▸ h.apart t)).2.2
    exact h.same_near k ht eq (limiting (h.force t).continuousAt ha.continuousAt
      (near.mono fun s he => (h.speed s).deriv.symm.trans he.deriv.self_of_nhds))
  have here : D ⊆ A := k.interval.subset_of_closure_inter_subset ho
    ⟨0,k.origin,h.same_near k k.origin hp hv⟩ step
  exact fun _ ht => (show q =ᶠ[𝓝 _] g from here ht).self_of_nhds

theorem Whole.maximal (h : Whole M q v) : MaximalFlight M (q 0) (v 0) univ q := by
  refine ⟨⟨isOpen_univ,isPreconnected_univ,mem_univ _,fun t _ => h.physical t⟩,rfl,
    h.speed 0,?_,⟨fun k => (not_bddAbove_univ k).elim,fun k => (not_bddBelow_univ k).elim⟩,
    fun _ _ _ => rfl,?_⟩
  · intro a _ b _
    simp [h.apart]
  · intro e D g k hg hv
    exact ⟨subset_univ _,h.agrees k hg.symm hv.deriv.symm⟩

theorem Swift.motion (h : Swift M d P V) :
    ∃ q, MaximalFlight M P V univ q ∧ ∀ t, d*(1+|t|) < gap (q t) := by
  obtain ⟨z,hz,r⟩ := h.whole
  have H : Whole M (fun t => (z t).1) (fun t => (z t).2) :=
    ⟨fun t => (positive _).mp ((mul_pos h.pos (by positivity)).trans (r t).1),
      fun t => (r t).2.fst,fun t => (r t).2.snd⟩
  exact ⟨_,by simpa only [hz] using H.maximal,fun t => (r t).1⟩

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## Moving along an affine line of velocities

If the direction leaves the three radial rates unchanged and has nonzero
relative velocities on every edge, the large parameters give complete
motions. For a collinear release one transverse vector suffices.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides.Scatter
open Turn (rates Feasible Rates)

variable {M : Masses} {P V W R : Triple3} {X U Z : E} {d : ℝ} {r : Rates}

lemma far (U : E) (hz : Z ≠ 0) : Tendsto (fun s : ℝ => ‖U+s • Z‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hp := norm_pos_iff.mpr hz
  filter_upwards [eventually_ge_atTop ((B+‖U‖)/‖Z‖)] with s hs
  have ha := (div_le_iff₀ hp).mp hs
  have h := norm_sub_norm_le (s • Z) (-U)
  rw [norm_neg,sub_neg_eq_add,add_comm (s • Z),norm_smul,Real.norm_eq_abs] at h
  linarith only [ha,h,mul_le_mul_of_nonneg_right (le_abs_self s) hp.le]

lemma fast (M : Masses) (U : E) (hx : 2*d < ‖X‖) (hz : Z ≠ 0) (ht : ⟪X,Z⟫ = 0) :
    ∀ᶠ s : ℝ in atTop, Fast M d X (U+s • Z) := by
  filter_upwards [(far U hz).eventually
    (eventually_ge_atTop (2*(d+2*cost M d)^2+(⟪X,U⟫/d)^2+1))] with s hs
  refine ⟨hx,?_⟩
  rw [inner_add_right,real_inner_smul_right,ht,mul_zero,add_zero]
  nlinarith only [hs,sq_nonneg (‖U+s • Z‖-1/2)]

lemma edges (V R : Triple3) (s : ℝ) :
    a (V+s • R) = a V+s • a R ∧ b (V+s • R) = b V+s • b R ∧
    c (V+s • R) = c V+s • c R := by
  simp only [a,b,c,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  exact ⟨by module,by module,by module⟩

lemma same_rates (V : Triple3) (h : rates P R = 0) (s : ℝ) :
    rates P (V+s • R) = rates P V := by
  obtain ⟨x,y,z⟩ := edges V R s
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  simp only [rates,x,y,z,inner_add_right,real_inner_smul_right,h.1,h.2.1,h.2.2,mul_zero,add_zero]

lemma growing (M : Masses) (V : Triple3) (hd : 0 < d) (hp : 2*d < gap P)
    (hr : Sundman.ordinary R) (h : rates P R = 0) :
    ∀ᶠ s : ℝ in atTop, Swift M d P (V+s • R) := by
  simp only [gap,lt_min_iff] at hp
  rw [ordinary_edges] at hr
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  filter_upwards [fast M (a V) hp.1 hr.1 h.1,fast M (b V) hp.2.1 hr.2.1 h.2.1,
    fast M (c V) hp.2.2 hr.2.2 h.2.2] with s x y z
  obtain ⟨e,f,g⟩ := edges V R s
  exact ⟨hd,e.symm ▸ x,f.symm ▸ y,g.symm ▸ z⟩

lemma flat (M : Masses) (hd : 0 < d) (hp : 2*d < gap P) (hc : Collinear P)
    (hr : Feasible P r) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V ≠ rows P W := by
  have ho := (positive P).mp (by linarith only [hd,hp])
  obtain ⟨V,_,hv,_⟩ := Turn.along_line ho hc hr
  obtain ⟨z,hz,k⟩ := Turn.off_axis ho
  have hn := real_inner_self_pos.mp k
  let R := Turn.pack z z
  have h : rates P R = 0 := by
    obtain ⟨t,ht⟩ := hc
    simp only [R,rates,Turn.first,Turn.second,Congruence.last,ht,
      inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
      hz,mul_zero,add_zero,neg_zero]
    rfl
  have r₀ : Sundman.ordinary R := by
    rw [ordinary_edges]
    change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
    simp only [R,Turn.first,Turn.second,Turn.third,neg_ne_zero,← two_smul ℝ]
    exact ⟨hn,hn,smul_ne_zero (by norm_num) hn⟩
  have good := growing M V hd hp r₀ h
  obtain ⟨s,hs⟩ := good.exists
  obtain ⟨t,ht,lt⟩ := (good.and ((far (a V) hn).eventually
    (eventually_gt_atTop ‖a (V+s • R)‖))).exists
  refine ⟨_,_,hs,ht,(same_rates V h s).trans hv,(same_rates V h t).trans hv,?_⟩
  intro eq
  have he := congrArg (fun a => a.1.2.2) eq
  change ⟪a (V+s • R),a (V+s • R)⟫ = ⟪a (V+t • R),a (V+t • R)⟫ at he
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,(edges V R t).1] at he
  exact (pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : 2 ≠ 0)).ne
    (by simpa only [R,Turn.first] using he)

end ThreeBody.Space.Sides.Scatter
end
end

/-!
## Amplifying an ambiguity

Let V and W have the same radial products and squared speeds on all
three edges, but different alternating products. Move the two velocities
out from their midpoint by the same factor. Each squared speed acquires
the same increment on the two sides of the comparison. The increment
is s(1+s) times the squared difference of the original edge velocities.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides.Scatter
open Turn (rates Rates)

variable {P V W R : Triple3} {d : ℝ}

lemma sub_edges (V W : Triple3) :
    a (V-W) = a V - a W ∧ b (V-W) = b V - b W ∧ c (V-W) = c V - c W := by
  simp only [a,b,c,Prod.fst_sub,Prod.snd_sub]
  exact ⟨by module,by module,by module⟩

lemma zero_rates (h : rows P V = rows P W) : rates P (V-W) = 0 := by
  obtain ⟨x,y,z⟩ := sub_edges V W
  simp only [rows,data,Prod.mk.injEq] at h
  rw [rates,x,y,z,inner_sub_right,inner_sub_right,inner_sub_right,
    h.1.2.1,h.2.1.2.1,h.2.2.2.1,sub_self,sub_self,sub_self]
  rfl

lemma distinct (hz : rates P R = 0) (hj : skew P R ≠ 0) : Sundman.ordinary R := by
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at hz
  obtain ⟨x,y,z⟩ := hz
  rw [Congruence.last P,Congruence.last R,inner_neg_left,inner_neg_right,
    neg_neg,inner_add_left,inner_add_right,inner_add_right,x,y] at z
  rw [skew,real_inner_comm (b P) (a R)] at hj
  rw [ordinary_edges]
  change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
  refine ⟨fun he => hj ?_,fun he => hj ?_,fun he => hj ?_⟩
  · rw [he,inner_zero_right] at z ⊢
    linarith
  · rw [he,inner_zero_right] at z ⊢
    linarith
  · rw [Congruence.last,neg_eq_zero] at he
    have e := congrArg (fun u => ⟪a P,u⟫) he
    simp only [inner_add_right,inner_zero_right,x] at e
    linarith

lemma skew_sub (P V W : Triple3) : skew P (V-W) = skew P V-skew P W := by
  simp only [skew,(sub_edges V W).1,(sub_edges V W).2.1,inner_sub_left,inner_sub_right]
  ring

lemma skew_add (P V R : Triple3) (s : ℝ) :
    skew P (V+s • R) = skew P V+s*skew P R := by
  simp only [skew,(edges V R s).1,(edges V R s).2.1,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

def mark (s : ℝ) (R : E) (x : ℝ × ℝ × ℝ) :=
  (x.1,x.2.1,x.2.2+s*(1+s)*⟪R,R⟫)

lemma update {X V W : E} (h : data X V = data X W) (s : ℝ) :
    data X (V+s • (V-W)) = mark s (V-W) (data X V) := by
  simp only [data,Prod.mk.injEq] at h
  simp only [data,mark,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,real_inner_comm W V,h.2.1,h.2.2,Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring⟩

lemma marked (h : rows P V = rows P W) (s : ℝ) :
    rows P (V+s • (V-W)) =
      (mark s (a V-a W) (rows P V).1,mark s (b V-b W) (rows P V).2.1,
       mark s (c V-c W) (rows P V).2.2) := by
  obtain ⟨x,y,z⟩ := sub_edges V W
  obtain ⟨i,j,k⟩ := edges V (V-W) s
  simp only [rows,Prod.mk.injEq] at h
  simp only [rows,i,j,k,x,y,z,update h.1,update h.2.1,update h.2.2]

lemma both (h : rows P V = rows P W) (s : ℝ) :
    rows P (V+s • (V-W)) = rows P (W+s • (W-V)) := by
  rw [marked h,marked h.symm,h,← neg_sub (a V) (a W),← neg_sub (b V) (b W),
    ← neg_sub (c V) (c W)]
  simp only [mark,inner_neg_left,inner_neg_right,neg_neg]

lemma recover {x y : ℝ × ℝ × ℝ} {U Z : E} {s : ℝ} (hs : 0 ≤ s)
    (u : mark s U x = mark s Z y) (v : mark (s+1) U x = mark (s+1) Z y) : x = y := by
  simp only [mark,Prod.mk.injEq] at u v
  refine Prod.ext u.1 (Prod.ext u.2.1 (sub_eq_zero.mp ?_))
  apply (mul_eq_zero.mp (show (2*s+2)*(x.2.2-y.2.2) = 0 from ?_)).resolve_left (by linarith)
  linear_combination (s+1)*(s+2)*u.2.2 - s*(s+1)*v.2.2

lemma two_times (h : rows P V = rows P W) {s : ℝ} (hs : 0 ≤ s)
    (u : Uniform P (V+s • (V-W))) (v : Uniform P (V+(s+1) • (V-W))) : Uniform P V := by
  rw [Uniform,marked h] at u v
  exact ⟨recover hs u.1 v.1,recover hs u.2 v.2⟩

theorem triangular (M : Masses) (hd : 0 < d) (hp : 2*d < gap P) (hn : ¬Collinear P)
    (r : Rates) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V = rows P W ∧ skew P V ≠ skew P W ∧ ¬Uniform P V := by
  have ho := (positive P).mp (by linarith only [hd,hp])
  obtain ⟨V,W,hv,hw,eq,j,u⟩ := Turn.alternatives ho hn r
  have forward := growing M V hd hp
    (distinct (zero_rates eq) (by rw [skew_sub];exact sub_ne_zero.mpr j)) (zero_rates eq)
  have reverse := growing M W hd hp
    (distinct (zero_rates eq.symm) (by rw [skew_sub];exact sub_ne_zero.mpr j.symm)) (zero_rates eq.symm)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((forward.and reverse).and (eventually_ge_atTop 0))
  have pick : ∃ s : ℝ, B ≤ s ∧ ¬Uniform P (V+s • (V-W)) := by
    by_contra! all
    exact u (two_times eq (hB B le_rfl).2 (all B le_rfl) (all (B+1) (by linarith)))
  obtain ⟨s,hs,hs'⟩ := pick
  obtain ⟨⟨hu,hv'⟩,hnn⟩ := hB s hs
  refine ⟨_,_,hu,hv',(same_rates V (zero_rates eq) s).trans hv,
    (same_rates W (zero_rates eq.symm) s).trans hw,both eq s,?_,hs'⟩
  rw [skew_add,skew_add,skew_sub,skew_sub]
  intro e
  have : (1+2*s)*(skew P V-skew P W) = 0 := by linear_combination e
  exact (mul_ne_zero (by linarith only [hnn]) (sub_ne_zero.mpr j)) this

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## Sharpness among motions that stay separated for all time -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space.Sides.Scatter
open Turn (Rates Feasible)

variable (M : Masses) {P : Triple3} (hp : Sundman.ordinary P) {r : Rates}
include hp

/-- Fix the actual positions, the three feasible radial rates and any
d below half the original minimum distance. Even within motions whose
three distances exceed d(1+|t|) at every real t, one fewer derivative
does not suffice to recover the three distance functions. -/
theorem separated (hr : Feasible P r) {d : ℝ} (hd : 0 < d) (hi : 2*d < gap P) :
    ∃ V W f g, MaximalFlight M P V univ f ∧ MaximalFlight M P W univ g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      (∀ t, d*(1+|t|) < gap (f t)) ∧ (∀ t, d*(1+|t|) < gap (g t)) ∧
      Observations (order P r - 1) f g ∧ ¬ History univ univ f g := by
  by_cases hc : Collinear P
  · obtain ⟨V,W,h,k,v,w,e⟩ := flat M hd hi hc hr
    obtain ⟨f,H,hf⟩ := h.motion
    obtain ⟨g,K,hg⟩ := k.motion
    refine ⟨V,W,f,g,H,K,v,w,hf,hg,?_,fun a => e ((inputs H K hp hp).mpr a).1⟩
    rw [order,ite_eq_left hc]
    exact same_first H K hp (v.trans w.symm)
  obtain ⟨V,W,h,k,v,w,e,j,u⟩ := triangular M hd hi hc r
  obtain ⟨f,H,hf⟩ := h.motion
  obtain ⟨g,K,hg⟩ := k.motion
  refine ⟨V,W,f,g,H,K,v,w,hf,hg,?_,?_⟩
  · rw [←v]
    exact until_last hc H K hp e
  exact fun a => ((inputs H K hp hp).mpr a).2.elim j u

end ThreeBody.Space.Sides.Scatter
end
end

@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space.Sides
open Turn (Rates Feasible)
variable (M : Masses) {P : Triple3} (hp : Sundman.ordinary P) {r : Rates}
include hp

/-- The two histories start at the prescribed triangle or collinear triple
and have the prescribed radial rates. -/
theorem rivals (hr : Feasible P r) :
    ∃ V W D F f g, MaximalFlight M P V D f ∧ MaximalFlight M P W F g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      Observations (order P r - 1) f g ∧ ¬ History D F f g := by
  have h := (Scatter.positive _).mpr hp
  obtain ⟨V,W,f,g,H,K,v,w,_,_,eq,ne⟩ :=
    Scatter.separated M hp hr (d := Scatter.gap P/3) (by linarith) (by linarith)
  exact ⟨V,W,univ,univ,f,g,H,K,v,w,eq,ne⟩

theorem possible : (∃ V D f, MaximalFlight M P V D f ∧ Turn.rates P V = r) ↔ Feasible P r := by
  constructor
  · rintro ⟨V,_,_,_,rfl⟩
    exact Turn.necessary P V
  intro hr
  obtain ⟨V,_,D,_,f,_,H,_,v,_⟩ := rivals M hp hr
  exact ⟨V,D,f,H,v⟩

/-- The least order for the fixed positions and rates. -/
theorem minimum (hr : Feasible P r) :
    IsLeast {n | Determines M P r n} (order P r) := by
  constructor
  · intro V Q W D F f g H K hq h
    rw [←h]
    exact (enough H K hp hq).mp
  intro n (hn : Determines M P r n)
  obtain ⟨_,_,_,_,_,_,H,K,v,_,eq,miss⟩ := rivals M hp hr
  by_contra! e
  exact miss (hn H K hp v fun i hi => eq i (by omega))

end ThreeBody.Space.Sides
end
end

/-! # IV. A scalar observation at a regular date or a binary encounter -/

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

/-- The order is uniform over both systems and independent of their lifetimes.
All derivatives use physical time, including order zero (the value itself). -/
theorem finite_launch :
    ∃ n : ℕ, ∀ {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3},
      MaximalFlight M X V D f → MaximalFlight N Y W F g →
      Sundman.ordinary X → Sundman.ordinary Y →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) 0 =
        iteratedDeriv i (inertiaAt N g) 0) ↔ SameRecord M N D F f g) := by
  obtain ⟨n,h⟩ := finite_record reading_iff
  refine ⟨n,?_⟩
  intro M N X Y V W D F f g H K hx hy
  exact h H K hx hy ⟨H.flight.origin,K.flight.origin⟩
    (by rw [H.position];exact hx) (by rw [K.position];exact hy)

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
