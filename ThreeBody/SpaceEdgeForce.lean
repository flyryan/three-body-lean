module

public import ThreeBody.SpaceVelocity

/-! # Physical momentum derivatives on one Hopf edge -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma raw_force (u : U) (v D : E) (A h : ℝ) :
    Y A D u ((2:ℝ) • Lt u v) - (2:ℝ) • Lt (X h D u ((2:ℝ) • Lt u v)) v =
      (-2*(A + h/2*‖v‖^2 + ⟪v,D⟫)) • u := by
  rw [X,Y,Lt_add,Lt_smul,Lt_smul,Lt_smul,Lt_smul,Lt_twice]
  have he := Lt_pair u v D
  rw [show Lt (Lt u v) D = _ from eq_sub_of_add_eq he]
  module

lemma shift_force {u w : U} {A h c vol : ℝ} {D : E} (d : E)
    (hu : 0 < ‖u‖^2) (hw : ⟪J u,w⟫ = 0)
    (hg : (‖u‖^2)^2 * (A + h/2*‖P u w‖^2 + ⟪P u w,D⟫) = c * vol) :
    Y A D u w - (2:ℝ) • Lt u d =
      (2:ℝ) • Lt (X h D u w) (P u w) +
      (2:ℝ) • Lt u ((-c*vol) • pull (Q u) - d) := by
  have hr := raw_force u (P u w) D A h
  rw [← canonical hu hw] at hr
  rw [eq_add_of_sub_eq hr,pull,Q_norm,sub_eq_add_neg,sub_eq_add_neg,
    ← neg_one_smul ℝ d,Lt_add_right,Lt_smul_right,Lt_smul_right,Lt_Q,Lt_smul_right]
  have hl : A + h/2*‖P u w‖^2 + ⟪P u w,D⟫ = c * vol / (‖u‖^2)^2 :=
    (eq_div_iff (pow_ne_zero 2 hu.ne')).mpr ((mul_comm _ _).trans hg)
  rw [hl]
  have hn := sq_pos_iff.mp hu
  match_scalars <;> field_simp

lemma db_ordinary {u w : U} (x : U) (F : E) (hu : 0 < ‖u‖^2) (hw : ⟪J u,w⟫ = 0) :
    db u w x ((2:ℝ) • Lt x (P u w) + (2:ℝ) • Lt u F) =
      (2*⟪u,x⟫) • P u w + ‖u‖^2 • F := by
  unfold db B
  rw [canonical hu hw,L_smul_right,L_add_right,L_smul_right,L_smul_right,LLt,
    ← canonical hu hw,eq_sub_of_add_eq (L_pair u x (P u w))]
  module

lemma P_rate {u w : ℝ → U} {x : U} {F : E}
    (hu : 0 < ‖u t‖^2) (hw : ⟪J (u t),w t⟫ = 0)
    (hx : HasDerivAt u x t)
    (hy : HasDerivAt w ((2:ℝ) • Lt x (P (u t) (w t)) + (2:ℝ) • Lt (u t) F) t) :
    HasDerivAt (fun s => P (u s) (w s)) F t := by
  have hh := (hx.norm_sq.inv hu.ne').smul (B_rate hx hy)
  rw [db_ordinary x F hu hw,B_recover (u t) (w t) |>.symm] at hh
  convert! hh using 1
  simp only [Pi.inv_apply]
  have hn := sq_pos_iff.mp hu
  match_scalars <;> field_simp
  ring

lemma P_flow {u w : ℝ → U} {h A c vol : ℝ} {D d : E}
    (hu : 0 < ‖u t‖^2) (hw : ⟪J (u t),w t⟫ = 0)
    (hg : (‖u t‖^2)^2 * (A + h/2*‖P (u t) (w t)‖^2 + ⟪P (u t) (w t),D⟫) = c * vol)
    (hx : HasDerivAt u (k • X h D (u t) (w t)) t)
    (hy : HasDerivAt w (k • (Y A D (u t) (w t) - (2:ℝ) • Lt (u t) d)) t) :
    HasDerivAt (fun s => P (u s) (w s)) (k • ((-c*vol) • pull (Q (u t)) - d)) t := by
  rw [shift_force d hu hw hg] at hy
  refine P_rate hu hw hx ?_
  rw [Lt_smul,Lt_smul_right,smul_comm (2:ℝ) k,smul_comm (2:ℝ) k,← smul_add]
  exact hy

end ThreeBody.Space
