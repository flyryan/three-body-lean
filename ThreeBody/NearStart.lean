module

public import ThreeBody.TransverseTime
public import ThreeBody.CoastTube

/-! # Lower bounds on the gaps during the start of a fall -/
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

lemma SeparatedBy.move {x y : Triple} (H : SeparatedBy d x) (hd : dist x y ≤ b) :
    SeparatedBy (d-b) y := by
  obtain ⟨h₁,h₂,h₃⟩ := distance_bounds hd
  exact ⟨by linarith only [H.1,(abs_le.mp h₁).2],
    by linarith only [H.2.1,(abs_le.mp h₂).2],by linarith only [H.2.2,(abs_le.mp h₃).2]⟩

lemma force_size {x : E} (hr : 0 < r) (h : r ≤ ‖x‖) :
    ‖pull x‖ ≤ 1/r^2 := by
  have hp := hr.trans_le h
  rw [pull,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  field_simp
  nlinarith only [pow_le_pow_left₀ hr.le h 2]

theorem gravity_ceiling (M : Masses) (hd : 0 < d) (hs : SeparatedBy d (distances Q)) :
    ‖M.accel Q‖ ≤ M.G*M.total/d^2 := by
  have ha := force_size hd hs.1
  have hb := force_size hd hs.2.1
  have hc := force_size hd hs.2.2
  unfold leftGap at ha
  unfold rightGap at hb
  rw [show M.G*M.total/d^2 = M.G * (M.total * (1/d^2)) by ring]
  simp only [Masses.accel,Prod.norm_def,max_le_iff,norm_smul,Real.norm_eq_abs,abs_of_pos M.grav]
  refine ⟨mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le⟩
  all_goals simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos M.h₁,abs_of_pos M.h₂,
    abs_of_pos M.h₃,Masses.total]
  · linarith only [mul_le_mul_of_nonneg_left ha M.h₂.le,mul_le_mul_of_nonneg_left hc M.h₃.le,
      mul_nonneg M.h₁.le (show 0 ≤ 1/d^2 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left ha M.h₁.le,mul_le_mul_of_nonneg_left hb M.h₃.le,
      mul_nonneg M.h₂.le (show 0 ≤ 1/d^2 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hc M.h₁.le,mul_le_mul_of_nonneg_left hb M.h₂.le,
      mul_nonneg M.h₃.le (show 0 ≤ 1/d^2 by positivity)]

omit [InnerProductSpace ℝ E] in
lemma half_clear (h₀ : SeparatedBy (2*d) (distances Q)) (hw : ‖V-Q‖ < d/2) :
    SeparatedBy d (distances V) := by
  have hs := lengths_lipschitz Q V
  rw [dist_comm Q,dist_eq_norm V] at hs
  exact (h₀.move (hs.trans (show 2*‖V-Q‖ ≤ d by linarith only [hw]))).mono (by linarith)

theorem Contact.early (H : Contact M T q v) (hd : 0 < d)
    (h₀ : SeparatedBy (2*d) (distances (q 0))) (hs : T^2 < d^3/(M.G*M.total)) :
    ∀ t ∈ Icc 0 T, SeparatedBy d (distances (q t)) := by
  have A : Arrival M T q v := ⟨H.stretch,H.continuous⟩
  have hg := mul_pos M.grav M.total_pos
  have h₁ : M.G*M.total/d^2/2*T^2 < d/2 := by
    field_simp
    linarith only [(lt_div_iff₀ hg).mp hs]
  have hz (t : ℝ) : coast (q 0) (v 0) t = q 0 := by simp [coast,H.rest]
  have hb := A.coast_tube (half_pos hd) (div_pos hg (pow_pos hd 2)).le h₁
    (fun u _ P hu => gravity_ceiling M hd (half_clear h₀ (by rwa [hz] at hu)))
  intro t ht
  exact half_clear h₀ (by simpa only [hz] using hb t ht)

end ThreeBody.Release
