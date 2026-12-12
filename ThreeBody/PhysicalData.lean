module

public import ThreeBody.RestoreFall

/-! # The two launch measurements in the original positions and velocities -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

variable {M : Masses} {F : Gaps} {T t : ℝ}

namespace Gaps
variable (F : Gaps)

lemma metric_eq (r t : E) :
    F.metric r t = ‖F.x r t‖^2 + ‖F.y r t‖^2 := by
  simpa only [F.ux,F.wx] using F.isometry (F.x r t) (F.y r t)

lemma pair_metric (r t a b : E) :
    F.p*⟪r,a⟫ + F.q*⟪t,b⟫ + F.s*⟪r+t,a+b⟫ =
    ⟪F.x r t,F.x a b⟫ + ⟪F.y r t,F.y a b⟫ := by
  have h := F.metric_eq (r+a) (t+b)
  have hx : F.x (r+a) (t+b) = F.x r t + F.x a b := by unfold x; module
  have hy : F.y (r+a) (t+b) = F.y r t + F.y a b := by unfold y; module
  rw [hx,hy,metric,show r+a+(t+b) = (r+t)+(a+b) by abel] at h
  simp only [norm_add_sq_real] at h
  have hr := F.metric_eq r t
  have ha := F.metric_eq a b
  simp only [metric,norm_add_sq_real] at hr ha
  linarith only [h,hr,ha]

end Gaps

namespace Masses
variable (M : Masses)

/-- Centered mass inner product expressed in pair differences. -/
def relative (Q V : Bodies E) :=
  M.m₁*M.m₂/M.total * ⟪Q.2.1-Q.1,V.2.1-V.1⟫ +
  M.m₂*M.m₃/M.total * ⟪Q.2.2-Q.2.1,V.2.2-V.2.1⟫ +
  M.m₁*M.m₃/M.total * ⟪Q.2.2-Q.1,V.2.2-V.1⟫

def spread (Q : Bodies E) := M.relative Q Q
def inward (Q V : Bodies E) := -M.relative Q V

def binding (Q : Bodies E) :=
  M.G*M.m₁*M.m₂/‖Q.2.1-Q.1‖ + M.G*M.m₂*M.m₃/‖Q.2.2-Q.2.1‖ +
    M.G*M.m₁*M.m₃/‖Q.2.2-Q.1‖

def energyOf (Q V : Bodies E) := M.spread V/2 - M.binding Q

theorem relative_eq (h : M.Represents F) (Q V : Bodies E) :
    M.relative Q V = ⟪(F.project Q).1,(F.project V).1⟫ +
      ⟪(F.project Q).2,(F.project V).2⟫ := by
  simp only [Gaps.project,← F.pair_metric,gap_sum,h.1,h.2.1,h.2.2.1]
  rfl

theorem spread_eq (h : M.Represents F) (Q : Bodies E) :
    M.spread Q = ‖(F.project Q).1‖^2+‖(F.project Q).2‖^2 := by
  simp only [spread,M.relative_eq h,real_inner_self_eq_norm_sq]

theorem centered_formula (Q : Bodies E) :
    M.spread Q + M.total * ‖M.center Q‖^2 =
      M.m₁*‖Q.1‖^2 + M.m₂*‖Q.2.1‖^2 + M.m₃*‖Q.2.2‖^2 := by
  obtain ⟨F,h⟩ := M.exists_euler
  have hh := M.inertia h Q.1 Q.2.1 Q.2.2
  rw [F.metric_eq] at hh
  rw [M.spread_eq h,center, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  refine Eq.trans ?_ hh
  congr 1
  have := M.total_pos
  field_simp

theorem inward_eq (h : M.Represents F) (Q V : Bodies E) :
    M.inward Q V = dilation (F.project Q).1 (F.project Q).2 (F.project V) := by
  rw [inward,M.relative_eq h]
  rfl

theorem binding_eq (h : M.Represents F) (Q : Bodies E) :
    M.binding Q = F.frame.V (F.project Q).1 (F.project Q).2 := by
  rw [←F.potential_eq]
  simp only [Gaps.project,F.ux,F.wx]
  exact (M.potential h Q.1 Q.2.1 Q.2.2).symm

theorem energy_eq (h : M.Represents F) (Q V : Bodies E) :
    M.energyOf Q V = launchEnergy F.frame (F.project Q).1 (F.project Q).2 (F.project V) := by
  rw [energyOf,M.spread_eq h,M.binding_eq h]
  rfl

lemma spread_deriv {q : ℝ → Bodies E} {V : Bodies E} (hv : HasDerivAt q V t) :
    HasDerivAt (fun s => M.spread (q s)) (-2*M.inward (q t) V) t := by
  obtain ⟨F,h⟩ := M.exists_euler
  have ha := F.project_deriv hv
  have hx : HasDerivAt (fun s => (F.project (q s)).1) (F.project V).1 t := ha.fst
  have hy : HasDerivAt (fun s => (F.project (q s)).2) (F.project V).2 t := ha.snd
  simp only [M.spread_eq h,inward,M.relative_eq h]
  convert! hx.norm_sq.add hy.norm_sq using 1
  ring

end Masses

end ThreeBody
