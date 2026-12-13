module

public import ThreeBody.CircleTest

/-! # A nonvanishing difference on a closed annulus for any continuous injection of the plane -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ThreeBody.PlaneMap
variable {f g : ℂ → ℂ} {r : ℝ} {x y : ℂ}

def weight (r : ℝ) (z : ℂ) := min 1 (max 0 (‖z‖/r-1))

theorem weight_range (r : ℝ) (z : ℂ) : weight r z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma weight_small (hr : 0 < r) (h : ‖x‖ ≤ r) : weight r x = 0 := by
  rw [weight,max_eq_left (sub_nonpos.mpr ((div_le_one hr).mpr h)),min_eq_right zero_le_one]

lemma weight_circle (hr : 0 < r) (h : x ∈ sphere 0 (2*r)) : weight r x = 1 := by
  rw [weight,mem_sphere_zero_iff_norm.mp h,mul_div_cancel_right₀ _ hr.ne']
  norm_num

def gap (f : ℂ → ℂ) (x : ℂ) (r : ℝ) (z : ℂ) :=
  f (x+z) - f (x-weight r z • z)

lemma gap_cont (hc : Continuous f) (x : ℂ) (r : ℝ) : Continuous (gap f x r) := by
  unfold gap weight
  fun_prop

lemma gap_ne (hi : Function.Injective f) (x : ℂ) (r : ℝ) (hy : y ≠ 0) :
    gap f x r y ≠ 0 := by
  intro hg
  have hp := hi (sub_eq_zero.mp hg)
  have hh : (1+weight r y) • y = 0 := by
    rw [add_smul,one_smul]
    exact add_eq_zero_iff_eq_neg.mpr (add_left_cancel (a := x) (by rw [hp,sub_eq_add_neg]))
  have ha := add_pos_of_pos_of_nonneg one_pos (weight_range r y).1
  exact (smul_ne_zero ha.ne' hy) hh

theorem separation (hc : Continuous f) (hi : Function.Injective f) (x : ℂ)
    (hr : 0 < r) : ∃ d : ℝ, 0 < d ∧
      ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 3*r → d ≤ ‖gap f x r z‖ := by
  let A := closedBall (0 : ℂ) (3*r) \ ball 0 r
  have hk : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have ha (z : ℂ) : z ∈ A ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ 3*r := by
    simp only [A,Set.mem_sdiff,mem_closedBall_zero_iff,mem_ball_zero_iff,not_lt,and_comm]
  have hn : (r : ℂ) ∈ A := by
    rw [ha,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact ⟨le_rfl,by linarith only [hr]⟩
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn ⟨_,hn⟩ (gap_cont hc x r).norm.continuousOn
  have hp := norm_pos_iff.mp (hr.trans_le ((ha z).mp hz).1)
  exact ⟨_,norm_pos_iff.mpr (gap_ne hi x r hp),fun u h₁ h₂ => hm ((ha u).mpr ⟨h₁,h₂⟩)⟩

end ThreeBody.PlaneMap
