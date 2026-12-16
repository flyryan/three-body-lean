module

public import ThreeBody.SpatialSignalIdentity
public import Mathlib.Analysis.Calculus.MeanValue

/-! # A mean value estimate for functions with equal derivatives of every order -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {r s : ℝ → ℝ} {x : ℝ}

def SmoothAt (r : ℝ → ℝ) (x : ℝ) :=
  ∀ k, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedDeriv k r) y

lemma SmoothAt.shift (h : SmoothAt r x) : SmoothAt (deriv r) x := by
  intro k
  simpa only [iteratedDeriv_succ'] using h (k+1)

lemma SmoothAt.first (h : SmoothAt r x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ r y := by
  simpa only [iteratedDeriv_zero] using h 0

theorem flat (hr : SmoothAt r x) (hs : SmoothAt s x)
    (he : ∀ k, iteratedDeriv k r x = iteratedDeriv k s x) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ‖r y - s y‖ ≤ ‖y-x‖^n := by
  have h₀ : r x = s x := by simpa using he 0
  induction n generalizing r s with
  | zero =>
    have hc := (hr.first.self_of_nhds.continuousAt.sub
      hs.first.self_of_nhds.continuousAt).norm
    have hh : ‖r x-s x‖ < 1 := by simp [h₀]
    filter_upwards [hc.eventually (gt_mem_nhds hh)] with y hy
    exact (show ‖r y-s y‖ < 1 from hy).le.trans (pow_zero _).ge
  | succ n ih =>
    have hj (k : ℕ) : iteratedDeriv k (deriv r) x = iteratedDeriv k (deriv s) x := by
      simpa only [iteratedDeriv_succ'] using he (k+1)
    have hh := ih hr.shift hs.shift hj (by simpa using hj 0)
    obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp (hr.first.and (hs.first.and hh))
    filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    have hg (u : ℝ) (hu : u ∈ Metric.closedBall x ‖y-x‖) : dist u x < d :=
      (Metric.mem_closedBall.mp hu).trans_lt (by
        rw [←dist_eq_norm]
        exact Metric.mem_ball.mp hy)
    have hc := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_deriv_le
      (f:=r-s) (C:=‖y-x‖^n) (fun u hu =>
        (hb (hg u hu)).1.sub (hb (hg u hu)).2.1) (fun u hu => by
          obtain ⟨hu₁,hu₂,hu₃⟩ := hb (hg u hu)
          rw [deriv_sub hu₁ hu₂]
          exact hu₃.trans (pow_le_pow_left₀ (norm_nonneg _)
            (by rw [←dist_eq_norm]; exact Metric.mem_closedBall.mp hu) n))
      (Metric.mem_closedBall_self (norm_nonneg _))
      (show y ∈ Metric.closedBall x ‖y-x‖ by rw [Metric.mem_closedBall,dist_eq_norm])
    simpa only [Pi.sub_apply,h₀,sub_self,sub_zero,pow_succ] using hc

end ThreeBody.Space.Signal
