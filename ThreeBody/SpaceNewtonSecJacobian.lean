module

public import ThreeBody.SpaceNewtonSecDefect
public import ThreeBody.SpaceNewtonTransportHessian

/-! # The inverse-cube tensor between any two separated points. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

open Transport

def hat (u : E) := ‖u‖⁻¹ • u

lemma hat_norm (hp : 0 < ‖u‖) : ‖hat u‖ = 1 := by
  rw [hat,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']

lemma hat_bound (hd : 0 < d) (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) :
    Bound ‖u-v‖ 1 (2/d) (hat u) (hat v) := by
  have hp := hd.trans_le hu
  have hq := hd.trans_le hv
  refine ⟨(hat_norm hp).le,(hat_norm hq).le,?_⟩
  have he : (‖u‖:ℝ) • (hat u - hat v) = u-v - (‖u‖-‖v‖) • hat v := by
    rw [smul_sub,sub_smul,hat,hat,smul_smul,smul_smul,smul_smul,
      mul_inv_cancel₀ hp.ne',mul_inv_cancel₀ hq.ne',one_smul,one_smul]
    abel
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ d]
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  rw [← Real.norm_of_nonneg hp.le,← norm_smul,he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,hat_norm hq,mul_one,Real.norm_eq_abs,two_mul]
  exact add_le_add le_rfl (abs_norm_sub_norm_le _ _)

lemma inverse_length (hd : 0 < d) (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) :
    Bound ‖u-v‖ (1/d) (1/d^2) ‖u‖⁻¹ ‖v‖⁻¹ := by
  have hi : Bound ‖u-v‖ 1 0 (1:ℝ) 1 := by constructor <;> simp
  have hj : Bound ‖u-v‖ (max ‖u‖ ‖v‖) 1 u v :=
    ⟨le_max_left _ _,le_max_right _ _,by simp⟩
  simpa only [one_mul,zero_add,div_eq_mul_inv,inv_pow,←sq] using hi.div hj.length hd hu hv

lemma variation_eq (u w : E) (h : 0 < ‖u‖) :
    variation u w =
      (‖u‖⁻¹*‖u‖⁻¹*‖u‖⁻¹) • (w-(3*⟪hat u,w⟫) • hat u) := by
  rw [variation,hat,smul_sub,real_inner_smul_left,smul_smul,smul_smul]
  congr 2 <;> field_simp

theorem variation_lip (hd : 0 < d) (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) (w : E) :
    ‖variation u w-variation v w‖ ≤ (24*‖w‖/d^4)*‖u-v‖ := by
  have hh := hat_bound hd hu hv
  have hr := inverse_length hd hu hv
  have hw : Bound ‖u-v‖ ‖w‖ 0 w w := ⟨le_rfl,le_rfl,by simp⟩
  have ht : Bound ‖u-v‖ 3 0 (3:ℝ) 3 := by constructor <;> norm_num
  have hm := hw.sub ((ht.mul (hh.innerProd hw)).smul hh)
  have H := (((hr.mul hr).mul hr).smul hm).rise
  rw [variation_eq u w (hd.trans_le hu),variation_eq v w (hd.trans_le hv)]
  convert H using 2
  field_simp
  ring

end Ribbon.Sec

end Newton

end ThreeBody.Space
