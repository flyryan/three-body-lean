module

public import ThreeBody.SpaceKinetic

/-! # Translation and differentiation of a centered triple -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma center_sub_diag (M : Masses) (q : Bodies E) (x : E) :
    M.center (q - (x,x,x)) = M.center q - x := by
  apply (smul_right_injective E M.total_pos.ne')
  dsimp only
  rw [mass_center,smul_sub,mass_center]
  simp only [Prod.fst_sub,Prod.snd_sub,Masses.total]
  module

lemma translate (M : Masses) (q : Bodies E) (x : E) :
    centered M (q - (x,x,x)) = centered M q := by
  rw [centered,center_sub_diag,centered]
  simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right,and_self]

lemma anchor (M : Masses) (q : Bodies E) :
    centered M (0,q.2.1-q.1,-(q.1-q.2.2)) = centered M q := by
  rw [← translate M q q.1,neg_sub]
  apply congrArg (centered M)
  simp [Prod.ext_iff]

lemma centered_id {q : Bodies E} (h : M.center q = 0) : centered M q = q := by
  rw [centered,h]
  exact sub_zero q

lemma centered_smul (M : Masses) (c : ℝ) (q : Bodies E) :
    centered M (c • q) = c • centered M q := by
  have h : M.center (c • q) = c • M.center q := by
    simp only [Masses.center,Prod.smul_fst,Prod.smul_snd]
    module
  simp only [centered,h,smul_sub,Prod.smul_mk]

lemma centered_deriv (M : Masses) {q : ℝ → Bodies E} {v : Bodies E}
    (hq : HasDerivAt q v t) : HasDerivAt (fun s => centered M (q s)) (centered M v) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) v.1 t := hq.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) v.2.1 t := hq.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) v.2.2 t := hq.snd.snd
  have hc : HasDerivAt (fun s => M.center (q s)) (M.center v) t :=
    (((h₁.const_smul M.m₁).add (h₂.const_smul M.m₂)).add
      (h₃.const_smul M.m₃)).const_smul M.total⁻¹
  exact hq.sub (hc.prodMk (hc.prodMk hc))

end ThreeBody.Space
