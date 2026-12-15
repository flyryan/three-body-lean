module

public import ThreeBody.SpatialClock

/-! # Smooth dependence of the regularized field on energy and phase -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Advance
abbrev State := ℝ × Phase × ℝ

attribute [local fun_prop] L_smooth Lt_smooth ContDiffAt.inner

variable {x : State}

lemma y₁ (M : Masses) (x : State) :
    ContDiffAt ℝ 1 (fun y : State => Y₁ M y.1 y.2.1) x := by
  unfold Y₁ Y A₁ D₁ r₂ r₃ d₂ d₃ b₂ b₃ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma y₂ (M : Masses) (x : State) :
    ContDiffAt ℝ 1 (fun y : State => Y₂ M y.1 y.2.1) x := by
  unfold Y₂ Y A₂ D₂ r₃ r₁ d₃ d₁ b₃ b₁ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma y₃ (M : Masses) (x : State) :
    ContDiffAt ℝ 1 (fun y : State => Y₃ M y.1 y.2.1) x := by
  unfold Y₃ Y A₃ D₃ r₁ r₂ d₁ d₂ b₁ b₂ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma phase : ContDiffAt ℝ 1 (fun y : State => y.2.1) x := by fun_prop

lemma shift (M : Masses) (hx : 0 < R x.2.1) :
    ContDiffAt ℝ 1 (fun y : State => delta M y.1 y.2.1) x := by
  unfold delta
  refine (((R_smooth _).comp x phase).inv hx.ne').smul ?_
  have hx₁ := (X₁_smooth M x.2.1).comp x phase
  have hx₂ := (X₂_smooth M x.2.1).comp x phase
  have hx₃ := (X₃_smooth M x.2.1).comp x phase
  have hy₁ := y₁ M x
  have hy₂ := y₂ M x
  have hy₃ := y₃ M x
  simp only [Function.comp_def] at hx₁ hx₂ hx₃
  unfold db B
  fun_prop

lemma vector (M : Masses) (hx : 0 < R x.2.1) :
    ContDiffAt ℝ 1 (fun y : State => field M y.1 y.2.1) x := by
  have hd := shift M hx
  have hx₁ := (X₁_smooth M x.2.1).comp x phase
  have hx₂ := (X₂_smooth M x.2.1).comp x phase
  have hx₃ := (X₃_smooth M x.2.1).comp x phase
  have hy₁ := y₁ M x
  have hy₂ := y₂ M x
  have hy₃ := y₃ M x
  simp only [Function.comp_def] at hx₁ hx₂ hx₃
  unfold field
  fun_prop

end Advance

end ThreeBody.Space
