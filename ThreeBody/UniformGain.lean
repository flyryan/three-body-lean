module

public import ThreeBody.TrialEstimate
public import ThreeBody.WidenEnergy

/-! # Growth above the starting potential independent of the diameter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Spread
open Sundman

lemma project_ray (F : Gaps) (Q V : Bodies E) (r : ℝ) :
    F.project (Q+r • V) = F.project Q+r • F.project V := by
  apply Prod.ext <;> simp only [Gaps.project,Gaps.x,Gaps.y,leftGap,rightGap,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;> module

lemma adjusted (M : Masses) {U : ℝ} (hu : 0 < U)
    (hz : (h/U)^2 * (12*weight M + h*(h/sumCoeff M)^2*t^2) ≤ 12*weight M) :
    h^2+h^5*t^2/(12*kappa M^2) ≤ U^2 := by
  have h₁ := Sundman.weight_pos M
  have h₂ := sumCoeff_pos M
  have hs : kappa M^2 = sumCoeff M^2 * weight M := by
    rw [kappa,← sumCoeff_eq,mul_pow,sq_sqrt h₁.le]
  rw [hs]
  field_simp at hz ⊢
  linarith only [hz]

theorem uniform_gain (H : Contact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (ht : t ∈ Ioo 0 T) : h^2 + h^5*t^2/(12*kappa M^2) ≤ M.binding (q t)^2 := by
  have ho := ordinary_triangle M (H.rank _ (Ioo_subset_Ico_self ht))
  have hv := binding_pos M ho
  have hw := Sundman.weight_pos M
  have hc := sumCoeff_pos M
  let g := h/sumCoeff M
  let b := h/M.binding (q t)
  let a := h*b*g/(8*weight M)
  have hg : 0 < g := div_pos hh hc
  have hb : 0 < b := div_pos hh hv
  have ha : 0 < a := div_pos (mul_pos (mul_pos hh hb) hg) (by positivity)
  have heq : 8*weight M*a = h*b*g := mul_div_cancel₀ _ (by positivity)
  apply adjusted M hv
  apply Brake.optimize_bow hh hw heq
  obtain ⟨F,hf⟩ := M.exists_euler
  have h₀ := H.initial_energy hf
  rw [he] at h₀
  have hl := diameter_size M (wide_le ho)
  rw [M.spread_eq hf,show weight M*2^2 = 4*weight M by ring] at hl
  apply (H.arc hf).test_bow (H.column_rest F) h₀ ht hh hb hg ha _ _ hl
  intro r hr
  have h₁ := regular_columns F (enlarged ho hr)
  have h₂ := widened M ho hr (show sumCoeff M*g = h from mul_div_cancel₀ _ hc.ne')
    (show M.binding (q t)*b = h from mul_div_cancel₀ _ hv.ne')
  rw [M.binding_eq hf] at h₂
  rw [project_ray] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Spread

end ThreeBody.Release
