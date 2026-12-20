module

public import ParabolicEscape.Realize

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

/-- The logarithmic correction for a general orientation is not
    constant in logarithmic time. In the compact variable it vanishes. -/
def delay (C L:Chart) (s:ℝ) := (-6*Real.log s) • C + L
def extra (C L:Chart) (s:ℝ) := s^2 • delay C L s

@[simp] lemma extra_zero (C L:Chart) : extra C L 0=0 := by simp [extra]
lemma expand_extra (C L:Chart) (s:ℝ) :
    extra C L s=(-6*s*(s*Real.log s)) • C+s^2 • L := by
  rw [extra,delay,smul_add,smul_smul]
  congr 2
  ring

@[fun_prop] lemma extra_cont (C L:Chart) : Continuous (extra C L) := by
  simp_rw [show extra C L=(fun s=>(-6*s*(s*Real.log s)) • C+s^2 • L) from
    funext (expand_extra C L)]
  exact (((continuous_const.mul continuous_id').mul Real.continuous_mul_log).smul
    continuous_const).add ((continuous_id'.pow 2).smul continuous_const)

def rate (C L:Chart) (s:ℝ) := s^8 • (C-(1/3:ℝ) • delay C L s)
def bend (C L:Chart) (s:ℝ) := (4/9:ℝ) • delay C L s - (5/3:ℝ) • C

@[simp] lemma rate_zero (C L:Chart) : rate C L 0=0 := by simp [rate]

@[fun_prop] lemma rate_cont (C L:Chart) : Continuous (rate C L) := by
  have e:rate C L=fun t=>t^8 • C - (t^6/3) • extra C L t := by
    funext t
    rw [rate,extra,smul_sub,smul_smul,smul_smul]
    congr 2
    ring
  rw [e]
  fun_prop

lemma delay_deriv (C L:Chart) (p:0<t) :
    HasDerivAt (fun t=>delay C L (age t)) (age t^6 • C) t := by
  have g:=(((Real.hasDerivAt_log (age_pos p).ne').comp t (age_deriv p)).const_mul
      (-6:ℝ)).smul_const C
  have m:=age_pos p
  rw [show (-6:ℝ)*((age t)⁻¹*(-(age t)^7/6))=age t^6 by field_simp] at g
  exact g.add_const L

lemma extra_deriv (C L:Chart) (p:0<t) :
    HasDerivAt (fun t=>extra C L (age t)) (rate C L (age t)) t := by
  have g:=((age_deriv p).pow 2).smul (delay_deriv C L p)
  convert g using 1
  · rfl
  simp only [rate,Pi.pow_apply]
  module

lemma rate_deriv (C L:Chart) (p:0<t) :
    HasDerivAt (fun t=>rate C L (age t)) (age t^14 • bend C L (age t)) t := by
  have g:=((age_deriv p).pow 8).smul
    (((delay_deriv C L p).const_smul (1/3:ℝ)).const_sub C)
  convert g using 1
  · rfl
  simp only [bend,Pi.pow_apply,Pi.smul_apply]
  module

end VelocityTriangle
