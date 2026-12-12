module

public import ThreeBody.InverseLaunch
public import ThreeBody.Symmetric

/-! # The physical inverse-square forces in the two-column coordinates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

/-- A displacement divided by the cube of its length. This expression
is used for the physical equations only at nonzero displacements. -/
def pull (u : E) := (‖u‖^3)⁻¹ • u

namespace Euler
variable {ι : Type*} [Fintype ι] (D : Euler ι)

lemma force_x (x y : E) :
    (D.force x y).X x y = ∑ i, D.c i • pull (x + D.z i • y) := by
  simp only [Form.X, force, Finset.sum_smul, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold lam sep pull
  simp only [div_eq_mul_inv, smul_add, smul_smul, mul_assoc]

lemma force_y (x y : E) :
    (D.force x y).Y x y = ∑ i, (D.c i * D.z i) • pull (x + D.z i • y) := by
  simp only [Form.Y, force, Finset.sum_smul, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold lam sep pull
  simp only [div_eq_mul_inv]
  module

end Euler

lemma pull_rescale {a : ℝ} (ha : 0 < a) (b : ℝ) (x y : E) :
    pull (a • x + b • y) = (a^2)⁻¹ • pull (x + (b/a) • y) := by
  have he : a • x + b • y = a • (x + (b/a) • y) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ ha.ne']
  rw [he,pull,pull,norm_smul,Real.norm_of_nonneg ha.le,mul_pow,mul_inv,smul_smul,smul_smul]
  congr 1
  field_simp

lemma pull_x {a : ℝ} (ha : 0 < a) (b k : ℝ) (x y : E) :
    (k/a) • pull (x + (b/a) • y) = (k*a) • pull (a • x + b • y) := by
  rw [pull_rescale ha,smul_smul]
  congr 1
  field_simp

lemma pull_y {a : ℝ} (ha : 0 < a) (b k : ℝ) (x y : E) :
    (k/a*(b/a)) • pull (x + (b/a) • y) = (k*b) • pull (a • x + b • y) := by
  rw [pull_rescale ha,smul_smul]
  congr 1
  field_simp

namespace Gaps
variable (F : Gaps)

def forces (a b : ℝ) (r t : E) :=
  (F.k*F.p*a) • pull r + (F.k*F.q*b) • pull t + (F.k*F.s*(a+b)) • pull (r+t)

theorem resolved_x (x y : E) :
    (F.frame.force x y).X x y = F.forces F.a F.b (F.u x y) (F.w x y) := by
  rw [Euler.force_x, forces, F.uw, u, w]
  simp [frame,Fin.sum_univ_succ]
  rw [pull_x F.ha,pull_x F.hb,pull_x (add_pos F.ha F.hb)]
  abel

theorem resolved_y (x y : E) :
    (F.frame.force x y).Y x y = F.forces F.l F.j (F.u x y) (F.w x y) := by
  rw [Euler.force_y, forces, F.uw, u, w]
  simp [frame,Fin.sum_univ_succ]
  rw [pull_y F.ha,pull_y F.hb,pull_y (add_pos F.ha F.hb)]
  abel

/-- The squared area test is invariant in both directions. -/
lemma xy_rank (r t : E) : independent (F.x r t) (F.y r t) ↔ independent r t := by
  constructor
  · intro h
    apply Variational.rank_transfer h
    intro R hr ht
    simp [x,y,map_smul,hr,ht]
  intro h
  apply Variational.rank_transfer h
  intro R hr ht
  have hu := congrArg₂ F.u hr ht
  have hw := congrArg₂ F.w hr ht
  simp only [← show ∀ a b, R (F.u a b) = F.u (R a) (R b) from
    fun _ _ => by simp [u,map_smul],F.ux] at hu
  simp only [← show ∀ a b, R (F.w a b) = F.w (R a) (R b) from
    fun _ _ => by simp [w,map_smul],F.wx] at hw
  exact ⟨hu,hw⟩

end Gaps

end ThreeBody
