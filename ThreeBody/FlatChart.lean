module

public import ThreeBody.FlatFall

/-! # Shape coordinates that include all ordinary collinear releases -/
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

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

open Hill
variable {z : ℂ}

/-- After fixing the first two bodies at 0 and 1, place the third at 1+z.
Reflection lets us use the closed upper half-plane. -/
def shapes : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0 ∧ z ≠ -1}

def sides (z : ℂ) : Triple := (1,‖z‖,‖1+z‖)

def ratio (s : Triple) : ℂ := ⟨along s/s.1,across s/s.1⟩

lemma sides_cont : Continuous sides := by unfold sides; fun_prop

lemma ratio_at (ha : 0 < s.1) : ContinuousAt ratio s := by
  have hc : ContinuousAt along s := by
    unfold along
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos (by norm_num) ha).ne'
  have hd : ContinuousAt across s := by unfold across; fun_prop
  have hr := hc.div (continuousAt_fst (p := s)) ha.ne'
  have hi := hd.div (continuousAt_fst (p := s)) ha.ne'
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hr.prodMk hi)

lemma ordinary_sides : Hill.positive (sides z) ↔ z ≠ 0 ∧ z ≠ -1 := by
  have hn : 1+z ≠ 0 ↔ z ≠ -1 := by rw [add_comm,ne_eq,add_eq_zero_iff_eq_neg]
  simp [Hill.positive,sides,norm_pos_iff,hn]

lemma model_distances (A : Axes E) (z : ℂ) :
    distances (bend A 1 z.re z.im) = sides z := by
  have hn (w : ℂ) : ‖w.re • A.u+w.im • A.w‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,A.hu,A.hw,
      real_inner_smul_left,real_inner_smul_right,A.perp,Complex.sq_norm,Complex.normSq_apply]
    ring
  simp only [distances,sides,bend,leftGap,rightGap,sub_zero,add_sub_cancel_left,
    one_smul,A.hu,hn z]
  have he := hn (1+z)
  simpa [Complex.add_re,Complex.add_im,add_smul,add_assoc] using he

lemma ratio_scale (ha : 0 < a) (hz : 0 ≤ z.im) :
    ratio (a • sides z) = z := by
  have hr : along (a • sides z) = a*z.re := by
    simp only [along,sides,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,Complex.sq_norm,
      Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    field_simp
    ring
  have hi : across (a • sides z) = a*z.im := by
    rw [across,hr]
    simp only [sides,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,mul_pow,← mul_sub,
      Complex.sq_norm_sub_sq_re]
    rw [← mul_pow,sqrt_sq (mul_nonneg ha.le hz)]
  rw [ratio,hr,hi]
  apply Complex.ext <;>
    simp only [sides,Prod.smul_fst,smul_eq_mul,mul_one,mul_div_cancel_left₀ _ ha.ne']

lemma render_ratio (A : Axes E) (ha : 0 < s.1) :
    A.render s = s.1 • bend A 1 (ratio s).re (ratio s).im := by
  simp only [Axes.render,bend,ratio,Prod.smul_mk,smul_zero,one_smul,smul_add,smul_smul,
    mul_div_cancel₀ _ ha.ne']

end Edge

end ThreeBody.Release
