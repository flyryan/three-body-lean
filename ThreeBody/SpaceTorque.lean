module

public import ThreeBody.SpacePairing

/-! # Rotation generators without division by the edge length -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

def generator (u : U) (x y : E) : U := Lt (Lt u x) y - ⟪x,y⟫ • u

lemma generator_eq (u : U) (x y : E) :
    L u (generator u x y) = ⟪Q u,x⟫ • y - ⟪Q u,y⟫ • x := by
  ext i
  fin_cases i <;> simp [generator,L,Lt,Q,dot3] <;> ring

lemma angular_edge {u w : U} (hu : 0 < ‖u‖^2) (hw : ⟪J u,w⟫ = 0) (x y : E) :
    ⟪Q u,x⟫ * ⟪P u w,y⟫ - ⟪Q u,y⟫ * ⟪P u w,x⟫ = ⟪generator u x y,w⟫/2 := by
  conv_rhs => rw [canonical hu hw,real_inner_smul_right,← adjoint,generator_eq,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  rw [real_inner_comm (P u w) y,real_inner_comm (P u w) x]
  ring

def angular (p : Phase) (x y : E) : ℝ :=
  ⟪generator p.1.1 x y,p.2.1⟫/2 +
  ⟪generator p.1.2.1 x y,p.2.2.1⟫/2 + ⟪generator p.1.2.2 x y,p.2.2.2⟫/2

lemma generator_continuous (x y : E) : Continuous (fun u => generator u x y) := by
  have h (v : E) : Continuous (fun u => Lt u v) :=
    Ltmap.continuous.clm_apply (continuous_const (y := v))
  exact ((h y).comp (h x)).sub (continuous_id.const_smul (⟪x,y⟫))

theorem angular_continuous (x y : E) : Continuous (fun p => angular p x y) := by
  have hg := generator_continuous x y
  unfold angular
  fun_prop

lemma projected_pair (M : Masses) (p : Phase) (x y : E) :
    M.relative (components (pos M p) x) (components (vel M p) y) =
      ⟪leftGap (pos M p),x⟫ * ⟪P₁ p,y⟫ + ⟪rightGap (pos M p),x⟫ * ⟪P₂ p,y⟫ +
      ⟪(pos M p).1-(pos M p).2.2,x⟫ * ⟪P₃ p,y⟫ := by
  have h := pair_edges M (components (pos M p) x) (components (vel M p) y)
    ⟪P₁ p,y⟫ ⟪P₂ p,y⟫ ⟪P₃ p,y⟫
  simp only [components,smul_eq_mul,← real_inner_smul_left,momentum₁,momentum₂,momentum₃,
    inner_sub_left,Real.inner_apply] at h
  unfold components
  rw [h trivial trivial trivial]
  simp only [leftGap,rightGap,inner_sub_left,real_inner_smul_left]
  ring

theorem Valid.angular_eq (H : Valid M e p) (hv : 0 < vol p) (x y : E) :
    M.angular (pos M p) (vel M p) x y = angular p x y := by
  have ⟨a,b,c⟩ := (vol_pos p).mp hv
  have h₁ : ⟪J p.1.1,p.2.1⟫ = 0 := congrArg Prod.fst H.horizontal
  have h₂ : ⟪J p.1.2.1,p.2.2.1⟫ = 0 := congrArg (fun x : Bodies ℝ => x.2.1) H.horizontal
  have h₃ : ⟪J p.1.2.2,p.2.2.2⟫ = 0 := congrArg (fun x : Bodies ℝ => x.2.2) H.horizontal
  rw [Masses.angular,relative_symm M (components (vel M p) x),projected_pair,
    projected_pair,H.edges.1,H.edges.2.1,H.edges.2.2,P₁,P₂,P₃,angular,
    ← angular_edge a h₁,← angular_edge b h₂,← angular_edge c h₃]
  ring

end ThreeBody.Space
