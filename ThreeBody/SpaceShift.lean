module

public import ThreeBody.SpaceSection

/-! # Solving for the edge momenta with the weighted constraint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma centered_spread (M : Masses) (q : Bodies E) :
    M.spread (centered M q) = M.spread q := by
  simp only [Masses.spread,Masses.relative,centered,Prod.fst_sub,Prod.snd_sub,
    sub_sub_sub_cancel_right]

lemma fromP_centered (M : Masses) {v : Bodies E} (hv : M.center v = 0) :
    fromP M 0 (-(M.m₂ • v.2.1)) (M.m₁ • v.1) = v := by
  have hs := (mass_center M v).symm
  rw [hv,smul_zero] at hs
  have ht : -(M.m₂ • v.2.1) - M.m₁ • v.1 = M.m₃ • v.2.2 := by
    rw [← neg_eq_of_add_eq_zero_right hs]
    abel
  rw [fromP,sub_zero,zero_sub,neg_neg,ht,inv_smul_smul₀ M.h₁.ne',
    inv_smul_smul₀ M.h₂.ne',inv_smul_smul₀ M.h₃.ne']

lemma balanced_shift (M : Masses) (v : Bodies E) {a b c : ℝ} (h : 0 < a+b+c) :
    ∃ x y z : E, a • x + b • y + c • z = 0 ∧ fromP M x y z = centered M v := by
  let w := centered M v
  let y := -(M.m₂ • w.2.1)
  let z := M.m₁ • w.1
  let d := (a+b+c)⁻¹ • (b • y + c • z)
  refine ⟨0-d,y-d,z-d,?_,?_⟩
  · have he : (a+b+c) • d = b • y + c • z := smul_inv_smul₀ h.ne' _
    calc
      _ = (b • y + c • z) - (a+b+c) • d := by module
      _ = 0 := sub_eq_zero.mpr he.symm
  · have hh := fromP_shift M 1 0 y z d
    simp only [one_smul] at hh
    exact hh.trans (fromP_centered M (center_zero M v))

lemma balanced_unique {v w : Phase} (M : Masses)
    (hv : gauge v = 0) (hw : gauge w = 0)
    (hr : 0 < R v) (h₁ : r₁ v = r₁ w) (h₂ : r₂ v = r₂ w) (h₃ : r₃ v = r₃ w)
    (he : vel M v = vel M w) :
    P₁ v = P₁ w ∧ P₂ v = P₂ w ∧ P₃ v = P₃ w := by
  have hm₁ := momentum₁ M v
  have hm₂ := momentum₂ M v
  rw [he,momentum₁] at hm₁
  rw [he,momentum₂] at hm₂
  rw [gauge,b₁_eq,b₂_eq,b₃_eq] at hv hw
  rw [← h₁,← h₂,← h₃] at hw
  have a : P₃ v - P₃ w = P₁ v - P₁ w := by
    have := sub_eq_sub_iff_sub_eq_sub.mp hm₁.symm
    exact this
  have b : P₂ v - P₂ w = P₁ v - P₁ w :=
    (sub_eq_sub_iff_sub_eq_sub.mp hm₂.symm).symm
  have hh : R v • (P₁ v - P₁ w) = 0 := by
    calc
      _ = r₁ v • (P₁ v - P₁ w) + r₂ v • (P₂ v - P₂ w) + r₃ v • (P₃ v - P₃ w) := by
        rw [R,add_smul,add_smul,a,b]
      _ = 0 := by rw [smul_sub,smul_sub,smul_sub,sub_add_sub_comm,sub_add_sub_comm,hv,hw,sub_zero]
  have hx := (smul_eq_zero.mp hh).resolve_left hr.ne'
  exact ⟨sub_eq_zero.mp hx,sub_eq_zero.mp (b.trans hx),sub_eq_zero.mp (a.trans hx)⟩

end ThreeBody.Space
