module

public import ThreeBody.SpaceClifford

/-! # The three conserved constraints other than energy, one edge at a time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma edge_X (h : ℝ) (D : E) (u w : U) :
    (2:ℝ) • L u (X h D u w) = h • B u w + ‖u‖^2 • D := by
  rw [X,L_add_right,L_smul_right,L_smul_right,LLt,B]
  module

lemma total_X (M : Masses) (p : Phase) :
    (2:ℝ) • (L p.1.1 (X₁ M p) + L p.1.2.1 (X₂ M p) + L p.1.2.2 (X₃ M p)) = 0 := by
  rw [smul_add,smul_add,X₁,X₂,X₃,edge_X,edge_X,edge_X]
  unfold D₁ D₂ D₃ b₁ b₂ b₃ α₁ α₂ α₃ r₁ r₂ r₃
  module

lemma Q_deriv {u : ℝ → U} {x : U} (hu : HasDerivAt u (k • x) t) :
    HasDerivAt (fun s => Q (u s)) (k • (2:ℝ) • L (u t) x) t := by
  have h := L_deriv hu hu
  rw [L_smul,L_smul_right,L_comm x,← two_smul ℝ,smul_comm] at h
  exact h

lemma B_deriv {u w : ℝ → U} {x y : U} (hu : HasDerivAt u (k • x) t)
    (hw : HasDerivAt w (k • y) t) :
    HasDerivAt (fun s => B (u s) (w s)) (k • db (u t) (w t) x y) t := by
  have h := (L_deriv hu hw).const_smul (1/2:ℝ)
  rw [L_smul,L_smul_right,← smul_add,smul_comm,smul_add (1/2:ℝ)] at h
  exact h

lemma db_shift (u w x y : U) (d : E) :
    db u w x (y - (2:ℝ) • Lt u d) = db u w x y - ‖u‖^2 • d := by
  have hl : L u (y - (2:ℝ) • Lt u d) = L u y - (2:ℝ) • ‖u‖^2 • d := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ,L_add_right,L_smul_right,L_smul_right,LLt]
    module
  unfold db B
  rw [hl]
  module

lemma fiber_rate (u w : U) (h A : ℝ) (D d : E) :
    ⟪J u,Y A D u w - (2:ℝ) • Lt u d⟫ - ⟪J w,X h D u w⟫ = 0 := by
  simp only [Y,X,inner_sub_right,inner_add_right,real_inner_smul_right,J_perp,Lt_J]
  rw [← adjoint,← adjoint,J_swap,inner_neg_left]
  ring

lemma fiber_edge {u w : ℝ → U} {h A : ℝ} {D d : E}
    (hu : HasDerivAt u (k • X h D (u t) (w t)) t)
    (hw : HasDerivAt w (k • (Y A D (u t) (w t) - (2:ℝ) • Lt (u t) d)) t) :
    HasDerivAt (fun s => ⟪J (u s),w s⟫) 0 t := by
  convert! (J_deriv hu).inner ℝ hw using 1
  rw [J_skew _ (w t),real_inner_smul_right,real_inner_smul_right,← sub_eq_add_neg,← mul_sub,
      fiber_rate,mul_zero]

end ThreeBody.Space
