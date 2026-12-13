module

public import ThreeBody.BrakeTrial

/-! # An energy clock with unrestricted initial rate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

lemma weak_rate {f : ℝ → ℝ} {a d i h : ℝ}
    (hi : 0 < i) (hd : 0 < d) (he : d^2 = i*h) (hf : HasDerivAt f a t)
    (hb : f t ^ 2 + i*h ≤ i*a) :
    HasDerivAt (fun u => arctan (f u / d)) (a*d/(d^2+f t^2)) t ∧
      d/i ≤ a*d/(d^2+f t^2) := by
  have hp : 0 < d^2+f t^2 := by positivity
  constructor
  · convert! (hf.div_const d).arctan using 1
    field_simp
  rw [div_le_div_iff₀ hi hp,he]
  linarith only [mul_le_mul_of_nonneg_left hb hd.le]

theorem free_angle {f : ℝ → ℝ} {d i h : ℝ}
    (ht : 0 < T) (hi : 0 < i) (hd : 0 < d) (he : d^2 = i*h)
    (hc : ContinuousOn f (Ico 0 T))
    (hf : ∀ t ∈ Ioo 0 T, ∃ a, HasDerivAt f a t ∧ f t ^ 2 + i*h ≤ i*a) :
    d/i*T ≤ π/2-arctan (f 0/d) := by
  let g := fun t => arctan (f t / d) - d/i*t
  have hg (t : ℝ) (hu : t ∈ Ioo 0 T) : ∃ b, HasDerivAt g b t ∧ 0 ≤ b := by
    obtain ⟨a,ha,hb⟩ := hf t hu
    obtain ⟨hw,hw'⟩ := weak_rate hi hd he ha hb
    exact ⟨_,hw.sub ((hasDerivAt_id' t).const_mul (d/i)),by linarith only [hw']⟩
  have hm : MonotoneOn g (Ico 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      ((continuous_arctan.comp_continuousOn (hc.div_const d)).sub
        (continuousOn_const.mul continuousOn_id))
    · rw [interior_Ico]
      intro t hu
      obtain ⟨_,hw,_⟩ := hg t hu
      exact hw.differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro t hu
    obtain ⟨_,hw,hw'⟩ := hg t hu
    change 0 ≤ deriv g t
    rwa [hw.deriv]
  have hw : Tendsto (fun t => π/2 - d/i*t) (𝓝[<] T) (𝓝 (π/2 - d/i*T)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
  have hh : g 0 ≤ π/2 - d/i*T := by
    apply ge_of_tendsto hw
    filter_upwards [Ioo_mem_nhdsLT ht] with t hu
    exact (hm (left_mem_Ico.mpr ht) (Ioo_subset_Ico_self hu) hu.1.le).trans
      (sub_le_sub (arctan_lt_pi_div_two _).le le_rfl)
  unfold g at hh
  linarith only [hh]

end ThreeBody.Brake
