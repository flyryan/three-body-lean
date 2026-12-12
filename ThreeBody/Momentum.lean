module

public import ThreeBody.BinaryLineup
public import ThreeBody.CollapseBarrier

/-! # Centered angular momentum and a bound by size times kinetic energy -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def components (Q : Bodies E) (u : E) : Bodies ℝ :=
  (⟪Q.1,u⟫,⟪Q.2.1,u⟫,⟪Q.2.2,u⟫)

def Masses.angular (M : Masses) (Q V : Bodies E) (u z : E) :=
  M.relative (components Q u) (components V z) -
  M.relative (components V u) (components Q z)

lemma Gaps.components_eq (F : Gaps) (Q : Bodies E) (u : E) :
    F.project (components Q u) = (⟪(F.project Q).1,u⟫,⟪(F.project Q).2,u⟫) := by
  simp only [project,components,x,y,leftGap,rightGap,inner_add_left,inner_sub_left,
    real_inner_smul_left,smul_eq_mul]

def massColumns (F : Gaps) (q v : ℝ → Bodies E) : Path E :=
  ⟨fun t => (F.project (q t)).1,fun t => (F.project (q t)).2,
   fun t => (F.project (v t)).1,fun t => (F.project (v t)).2⟩

lemma Masses.angular_eq (h : M.Represents F) (q v : ℝ → Bodies E) (u z : E) (t : ℝ) :
    M.angular (q t) (v t) u z = spin (massColumns F q v) u z t := by
  simp only [angular,M.relative_eq h,F.components_eq,Real.inner_apply,spin,massColumns]
  ring

theorem Dynamics.angular {ι : Type*} [Fintype ι] {D : Euler ι} {P : Path E}
    (H : Dynamics D 0 1 P t) (u z : E) : HasDerivAt (spin P u z) 0 t := by
  convert! ((((inner_fixed H.dx u).mul (inner_fixed H.dv z)).add
      ((inner_fixed H.dy u).mul (inner_fixed H.dw z))).sub
      ((inner_fixed H.dv u).mul (inner_fixed H.dx z))).sub
      ((inner_fixed H.dw u).mul (inner_fixed H.dy z)) using 1
  simp only [Form.X,Form.Y,inner_neg_left,inner_add_left,real_inner_smul_left]
  ring

namespace Sundman

lemma term_sq (x y u z : E) :
    (⟪x,u⟫ * ⟪y,z⟫)^2 ≤ ‖u‖^2*‖z‖^2*‖x‖^2*‖y‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg (⟪x,u⟫*⟪y,z⟫)) ((abs_mul _ _).le.trans
    (mul_le_mul (abs_real_inner_le_norm x u) (abs_real_inner_le_norm y z)
      (abs_nonneg _) (by positivity))) 2
  rw [sq_abs] at h
  exact h.trans_eq (by ring)

lemma four_terms (a b c d : ℝ) : (a+b-c-d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b+c+d)]

theorem spin_bound (P : Path E) (u z : E) (t : ℝ) :
    (spin P u z t)^2 ≤ (1+8*‖u‖^2*‖z‖^2)*P.I t*P.energy2 t := by
  let x := P.x t
  let y := P.y t
  let r := P.v t
  let w := P.w t
  unfold spin Path.I Path.energy2
  apply (four_terms _ _ _ _).trans
  have h₁ := term_sq x r u z
  have h₂ := term_sq y w u z
  have h₃ := term_sq r x u z
  have h₄ := term_sq w y u z
  have h₅ : 0 ≤ (‖x‖^2+‖y‖^2)*(‖r‖^2+‖w‖^2) +
      8*‖u‖^2*‖z‖^2*(‖x‖^2*‖w‖^2+‖y‖^2*‖r‖^2) := by positivity
  dsimp only [x,y,r,w] at h₁ h₂ h₃ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Sundman

end ThreeBody
