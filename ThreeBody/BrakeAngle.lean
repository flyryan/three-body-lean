module

public import ThreeBody.BrakeClock
public import ThreeBody.VelocityMonotone
public import ThreeBody.ShapeComparison

/-! # An angular clock for any fixed trial pair of columns -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

lemma angle_rate {f : ℝ → ℝ} {a d i h : ℝ}
    (hi : 0 < i) (hd : 0 < d) (he : d^2 = i*h) (hf : HasDerivAt f a t)
    (hb : f t ^ 2 + i*h < i*a) :
    HasDerivAt (fun u => arctan (f u / d)) (a*d/(d^2+f t^2)) t ∧
      d/i < a*d/(d^2+f t^2) := by
  have hp : 0 < d^2+f t^2 := by positivity
  constructor
  · convert! (hf.div_const d).arctan using 1
    field_simp
  rw [div_lt_div_iff₀ hi hp,he]
  linarith only [mul_lt_mul_of_pos_left hb hd]

theorem angle_time {f : ℝ → ℝ} {d i h : ℝ}
    (ht : 0 < T) (hi : 0 < i) (hd : 0 < d) (he : d^2 = i*h) (hz : f 0 = 0)
    (hc : ContinuousOn f (Ico 0 T))
    (hf : ∀ t ∈ Ioo 0 T, ∃ a, HasDerivAt f a t ∧ f t ^ 2 + i*h < i*a) :
    d/i*T < π/2 := by
  let g := fun t => arctan (f t / d) - d/i*t
  have hm : StrictMonoOn g (Ico 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      ((continuous_arctan.comp_continuousOn (hc.div_const d)).sub
        (continuousOn_const.mul continuousOn_id))
    rw [interior_Ico]
    intro t hu
    obtain ⟨a,ha,hb⟩ := hf t hu
    obtain ⟨hg,hg'⟩ := angle_rate hi hd he ha hb
    exact ((hg.sub ((hasDerivAt_id' t).const_mul (d/i))).deriv.symm ▸
      (show (0:ℝ) < a*d/(d^2 + f t^2) - d/i*1 by linarith only [hg']))
  have hh : T/2 ∈ Ioo 0 T := ⟨half_pos ht,half_lt_self ht⟩
  have hp := hm (left_mem_Ico.mpr ht) (Ioo_subset_Ico_self hh) hh.1
  have hz' : g 0 = 0 := by simp [g,hz]
  have hw : Tendsto (fun t => π/2 - d/i*t) (𝓝[<] T) (𝓝 (π/2 - d/i*T)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
  have hh' : g (T/2) ≤ π/2 - d/i*T := by
    apply ge_of_tendsto hw
    filter_upwards [Ioo_mem_nhdsLT hh.2] with t hu
    exact (hm (Ioo_subset_Ico_self hh) ⟨hh.1.le.trans hu.1.le,hu.2⟩ hu.1).le.trans
      (sub_le_sub (arctan_lt_pi_div_two _).le le_rfl)
  linarith only [hz',hp,hh']

end ThreeBody.Brake
