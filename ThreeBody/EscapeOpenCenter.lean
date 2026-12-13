module

public import ThreeBody.EscapeOpenChart

/-! # Recovering the two centered physical triples from inverse coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace Projection
open Lift
variable {P : Start} {x u y v : ℂ}

lemma undo_units (ha : 0 < a) (x y : ℂ) :
    assemble a (a⁻¹ • x) (a⁻¹ • y) = assemble 1 x y := by
  unfold assemble
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> match_scalars <;> field_simp

lemma center_zero (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) {Q : Bodies ℂ}
    (h : M.center Q = 0) : Q.1 + Q.2.1 + Q.2.2 = 0 := by
  rw [Masses.center,h₂,h₃,← smul_add,← smul_add,smul_eq_zero] at h
  exact (smul_eq_zero.mp (h.resolve_left (inv_ne_zero M.total_pos.ne'))).resolve_left M.h₁.ne'

lemma from_gaps {Q : Bodies ℂ} (h : Q.1 + Q.2.1 + Q.2.2 = 0) :
    assemble 1 (leftGap Q) (outerGap Q) = Q := by
  simp only [assemble,leftGap,outerGap,one_smul,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> linear_combination -h/3

lemma restore (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) {Q : Bodies ℂ}
    (h : M.center Q = 0) (ha : 0 < a) :
    assemble a (takeX a Q) (takeY a Q) = Q := by
  rw [takeX,takeY,undo_units ha,from_gaps (center_zero h₂ h₃ h)]

lemma decoded (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < half (takeX a P.1)) (hs : P ∈ surface M E) :
    0 < length (decode a b P) ∧ defect (decode a b P) = 1 ∧ point a b (decode a b P) = P := by
  refine ⟨phase_length hx _ _ _,phase_defect hx _ _ _,?_⟩
  rw [decode,point,phase_base hx,phase_vel hx]
  exact Prod.ext (restore h₂ h₃ hs.2.1 ha) (restore h₂ h₃ hs.2.2.1 hb)

end Projection

end ThreeBody.Release.Escape
