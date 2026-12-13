module

public import ThreeBody.TrialIntegral

/-! # Using a parabolic comparison with all three distances enlarged -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

variable {a b g h W : ℝ}

theorem Arc.test_bow (H : Arc D T P) (hp : Rest P) (he : P.h D 0 = -h)
    (ht : t ∈ Ioo 0 T) (hh : 0 < h) (hb : 0 < b) (hg : 0 < g) (ha : 0 < a)
    (u w : E) (hw : ‖u‖^2+‖w‖^2 ≤ 4*W)
    (hu : ∀ r : ℝ, 0 ≤ r → D.Regular (P.x t+r • u) (P.y t+r • w) ∧
      D.V (P.x t+r • u) (P.y t+r • w) * (b+g*r)^2 ≤ h * (b+g*r)) :
    3*(h*b^2)+(2*(2*h*b*g*a)-16*W*a^2)*t^2 ≤ 3*h := by
  refine H.test_curve hp he ht (bow t a (P.x t) u) (bow t a (P.y t) w)
    (by unfold bow;fun_prop) (by unfold bow;fun_prop) (by simp [bow]) (by simp [bow]) ?_ ?_
  · intro s hs
    refine ⟨_,_,bow_deriv _ _ _ _ _,bow_deriv _ _ _ _ _,?_⟩
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (-2*a*s))]
  intro s hs
  have hv : s ∈ Ico 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
  have hz := H.speed hv
  rw [he,Path.energy2] at hz
  have h₁ : h ≤ D.V (P.x s) (P.y s) := by
    linarith only [hz,sq_nonneg ‖P.v s‖,sq_nonneg ‖P.w s‖]
  have hd : 0 ≤ a*(t^2-s^2) :=
    mul_nonneg ha.le (sub_nonneg.mpr (pow_le_pow_left₀ hs.1.le hs.2.le 2))
  obtain ⟨h₂,h₃⟩ := hu _ hd
  have hz' := ray_pressure (H.regular hv) h₁ h₂
    (add_pos_of_pos_of_nonneg hb (mul_nonneg hg.le hd)) h₃
  apply le_trans _ hz'
  linarith only [mul_nonneg hh.le (sq_nonneg (g*(a*(t^2-s^2))))]

lemma optimize_bow (hh : 0 < h) (hw : 0 < W) (ha : 8*W*a = h*b*g)
    (hz : 3*(h*b^2)+(2*(2*h*b*g*a)-16*W*a^2)*t^2 ≤ 3*h) :
    b^2*(12*W+h*g^2*t^2) ≤ 12*W := by
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left hz (mul_pos (by norm_num : (0:ℝ) < 4) hw).le,
    congrArg (fun x => (x*(h*b*g-8*W*a))*t^2) ha]

end ThreeBody.Brake
