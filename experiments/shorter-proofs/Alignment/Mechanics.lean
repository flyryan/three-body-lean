module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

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

abbrev Bodies (E : Type*) := E × E × E

def leftGap (Q : Bodies E) := Q.2.1 - Q.1
def rightGap (Q : Bodies E) := Q.2.2 - Q.2.1
def triangle (Q : Bodies E) := independent (leftGap Q) (rightGap Q)

omit [InnerProductSpace ℝ E] in
lemma gap_sum (Q : Bodies E) : leftGap Q + rightGap Q = Q.2.2 - Q.1 := by
  unfold leftGap rightGap
  abel

/-- A displacement divided by the cube of its length. This expression
is used for the physical equations only at nonzero displacements. -/
def pull (u : E) := (‖u‖^3)⁻¹ • u

structure Masses where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  G : ℝ
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  grav : 0 < G

namespace Masses
variable (M : Masses)

/-- Newtonian acceleration of each labeled body. In the applications below
the three pair distances are positive everywhere on the open time interval. -/
def accel (Q : Bodies E) : Bodies E :=
  (M.G • (M.m₂ • pull (Q.2.1-Q.1) + M.m₃ • pull (Q.2.2-Q.1)),
   M.G • (M.m₃ • pull (Q.2.2-Q.2.1) - M.m₁ • pull (Q.2.1-Q.1)),
   M.G • (-(M.m₁ • pull (Q.2.2-Q.1)) - M.m₂ • pull (Q.2.2-Q.2.1)))

def binding (Q : Bodies E) :=
  M.G*M.m₁*M.m₂/‖Q.2.1-Q.1‖ + M.G*M.m₂*M.m₃/‖Q.2.2-Q.2.1‖ +
    M.G*M.m₁*M.m₃/‖Q.2.2-Q.1‖

/-- Twice the kinetic energy in the release frame. -/
def kinetic (V : Bodies E) := M.m₁*‖V.1‖^2 + M.m₂*‖V.2.1‖^2 + M.m₃*‖V.2.2‖^2

end Masses

namespace Uniform
def d12 (Q : Bodies E) := ‖Q.2.1-Q.1‖^2
def d23 (Q : Bodies E) := ‖Q.2.2-Q.2.1‖^2
def d13 (Q : Bodies E) := ‖Q.2.2-Q.1‖^2
end Uniform

namespace Gaps
def regular (u w : E) : Prop := 0 < ‖u‖ ∧ 0 < ‖w‖ ∧ 0 < ‖u+w‖
end Gaps

namespace Sundman
variable {Q : Bodies E}

def ordinary (Q : Bodies E) := Gaps.regular (leftGap Q) (rightGap Q)

-- Keep the published argument name M. The assertion is purely geometric.
set_option linter.unusedVariables false in
lemma ordinary_triangle (M : Masses) (h : triangle Q) : ordinary Q := by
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
