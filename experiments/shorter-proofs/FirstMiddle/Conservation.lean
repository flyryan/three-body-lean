module

public import FirstMiddle.Core
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Both conservation laws from one force identity

Pair the acceleration with an arbitrary test velocity. Each pair contributes
only the difference of the two test velocities. Actual velocities give the
work identity. Testing with coordinate projections gives the torque identity.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

namespace Masses
variable (M)

/-- The relative inner product is symmetric. -/
lemma rel_symm (Q V : Bodies E) : M.relative Q V = M.relative V Q := by
  simp only [relative,real_inner_comm (Q.2.1-Q.1),real_inner_comm (Q.2.2-Q.2.1),
    real_inner_comm (Q.2.2-Q.1)]

lemma rel_diff (hq : HasDerivAt q Q t) (hv : HasDerivAt v V t) :
    HasDerivAt (fun u => M.relative (q u) (v u))
      (M.relative (q t) V + M.relative Q (v t)) t := by
  have a := ((HasDerivAt.sub hq.snd.fst hq.fst).inner ℝ (HasDerivAt.sub hv.snd.fst hv.fst)).const_mul (M.m₁*M.m₂/M.total)
  have b := ((HasDerivAt.sub hq.snd.snd hq.snd.fst).inner ℝ (HasDerivAt.sub hv.snd.snd hv.snd.fst)).const_mul
    (M.m₂*M.m₃/M.total)
  have c := ((HasDerivAt.sub hq.snd.snd hq.fst).inner ℝ (HasDerivAt.sub hv.snd.snd hv.fst)).const_mul (M.m₁*M.m₃/M.total)
  convert! (a.add b).add c using 1
  simp only [relative, Pi.sub_apply, mul_add]
  abel

/-- Three edge forces before the inverse-square law is substituted. -/
def applied (a b c : E) : Bodies E :=
  (M.G • (M.m₂ • a + M.m₃ • c), M.G • (M.m₃ • b - M.m₁ • a),
    M.G • (-(M.m₁ • c) - M.m₂ • b))

lemma work (V : Bodies E) (a b c : E) :
    M.relative V (M.applied a b c) =
      -(M.G*M.m₁*M.m₂)*⟪V.2.1-V.1,a⟫ - (M.G*M.m₂*M.m₃)*⟪V.2.2-V.2.1,b⟫ -
        (M.G*M.m₁*M.m₃)*⟪V.2.2-V.1,c⟫ := by
  simp only [relative,applied,inner_sub_left,inner_sub_right,inner_add_right,
    inner_neg_right,real_inner_smul_right]
  have := M.total_pos
  field_simp
  unfold total
  ring

lemma project_force (Q : Bodies E) (z : E) :
    components (M.accel Q) z = M.applied ⟪pull (Q.2.1-Q.1),z⟫
      ⟪pull (Q.2.2-Q.2.1),z⟫ ⟪pull (Q.2.2-Q.1),z⟫ := by
  simp only [components,accel,applied,inner_add_left,inner_sub_left,inner_neg_left,
    real_inner_smul_left,smul_eq_mul]

lemma torque (Q : Bodies E) (u z : E) : M.angular Q (M.accel Q) u z = 0 := by
  rw [angular,M.rel_symm (components (M.accel Q) u),M.project_force,M.project_force,M.work,M.work]
  simp only [components,Real.inner_apply,pull,real_inner_smul_left,inner_sub_left]
  ring

lemma component_diff (hq : HasDerivAt q Q t) (u : E) :
    HasDerivAt (fun s => components (q s) u) (components Q u) t := by
  have h {x : ℝ → E} {y : E} (hx : HasDerivAt x y t) :
      HasDerivAt (fun s => ⟪x s,u⟫) ⟪y,u⟫ t := by
    simpa only [inner_zero_right,zero_add] using hx.inner ℝ (hasDerivAt_const t u)
  exact (h hq.fst).prodMk ((h hq.snd.fst).prodMk (h hq.snd.snd))

lemma angular_diff (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (M.accel (q t)) t)
    (u z : E) : HasDerivAt (fun s => M.angular (q s) (v s) u z) 0 t := by
  convert! (M.rel_diff (component_diff hq u) (component_diff hv z)).sub
    (M.rel_diff (component_diff hv u) (component_diff hq z)) using 1
  rw [add_comm (M.relative (components (v t) u) _),add_sub_add_right_eq_sub]
  exact (M.torque _ u z).symm

lemma edge_diff {x : ℝ → E} {y : E} (hx : HasDerivAt x y t) (hp : 0 < ‖x t‖) (k : ℝ) :
    HasDerivAt (fun s => k / ‖x s‖) (-k*⟪y,pull (x t)⟫) t := by
  have hn : HasDerivAt (fun s => ‖x s‖) (2*⟪x t,y⟫/(2*‖x t‖)) t := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hx.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  convert! (hasDerivAt_const t k).div hn hp.ne' using 1
  rw [pull,real_inner_smul_right,real_inner_comm y]
  field_simp
  ring

lemma binding_diff (hq : HasDerivAt q V t) (ho : Sundman.ordinary (q t)) :
    HasDerivAt (fun s => M.binding (q s)) (M.relative V (M.accel (q t))) t := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths ho
  have a := edge_diff (HasDerivAt.sub hq.snd.fst hq.fst) ha (M.G*M.m₁*M.m₂)
  have b := edge_diff (HasDerivAt.sub hq.snd.snd hq.snd.fst) hb (M.G*M.m₂*M.m₃)
  have c := edge_diff (HasDerivAt.sub hq.snd.snd hq.fst) hc (M.G*M.m₁*M.m₃)
  convert! (a.add b).add c using 1
  change M.relative V (M.applied _ _ _) = _
  rw [M.work]
  simp only [Pi.sub_apply]
  ring

lemma energy_diff (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (M.accel (q t)) t)
    (ho : Sundman.ordinary (q t)) :
    HasDerivAt (fun s => M.energyOf (q s) (v s)) 0 t := by
  convert! ((M.rel_diff hv hv).div_const 2).sub (M.binding_diff hq ho) using 1
  rw [M.rel_symm (M.accel (q t))]
  ring

theorem centered_formula (Q : Bodies E) :
    M.spread Q + M.total * ‖M.center Q‖^2 =
      M.m₁*‖Q.1‖^2 + M.m₂*‖Q.2.1‖^2 + M.m₃*‖Q.2.2‖^2 := by
  simp only [spread,relative,center,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm Q.1 Q.2.1,real_inner_comm Q.1 Q.2.2,real_inner_comm Q.2.1 Q.2.2]
  have := M.total_pos
  field_simp
  unfold total
  ring

end Masses


lemma Masses.center_deriv {q : ℝ → Bodies E} {t : ℝ} (M : Masses) {V : Bodies E} (h : HasDerivAt q V t) :
    HasDerivAt (fun s => M.center (q s)) (M.center V) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) V.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) V.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) V.2.2 t := h.snd.snd
  exact (((h₁.const_smul M.m₁).add (h₂.const_smul M.m₂)).add
    (h₃.const_smul M.m₃)).const_smul M.total⁻¹

namespace Release.Drop

private lemma at_start {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hd : ∀ s ∈ Icc 0 T, HasDerivAt f 0 s) (ht : t ∈ Icc 0 T) : f t = f 0 :=
  constant_of_has_deriv_right_zero (f := f) (a := 0) (b := T)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht

variable (H : Drop M T q v)
include H

theorem no_spin (ht : t ∈ Icc 0 T) (u z : E) : M.angular (q t) (v t) u z = 0 := by
  have hd := fun s hs => M.angular_diff (H.speed s hs) (H.newton s hs) u z
  rw [at_start hd ht, H.rest]
  simp [Masses.angular, Masses.relative, components]

theorem energy (ht : t ∈ Icc 0 T) : M.energyOf (q t) (v t) = -M.binding (q 0) := by
  have hd := fun s hs => M.energy_diff (H.speed s hs) (H.newton s hs)
    (Sundman.ordinary_triangle M (H.rank s hs))
  rw [at_start hd ht, H.rest]
  simp [Masses.energyOf, Masses.spread, Masses.relative]

theorem stationary (ht : t ∈ Icc 0 T) : M.center (v t) = 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (fun u => M.center (v u)) 0 s := by
    simpa only [M.center_accel] using M.center_deriv (H.newton s hs)
  rw [at_start hd ht, H.rest]
  simp [Masses.center]

end Release.Drop
end ThreeBody
