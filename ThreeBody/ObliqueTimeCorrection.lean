module

public import ThreeBody.ObliqueRate
public import ThreeBody.PowerTimeCorrection

/-! # The angular sign change of the cubic timing shift -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def residual (P : Track) (s m t : ℝ) :=
  (Power.elapsed.clock s (P.u t) - t) / P.ε^3 -
    m/s * (Power.first.clock s (P.u t) - 2 * Power.third.clock s (P.u t))

def residualRate (P : Track) (s m t : ℝ) :=
  (rate P s 0 t - 1) / P.ε^3 - m/s * (rate P s 1 t - 2 * rate P s 3 t)

lemma Near.residual_law (N : Near P s lam K Tmax c) (m : ℝ) :
    ContinuousOn (residual P s m) (Icc 0 P.T) ∧
    (∀ t ∈ Ioo 0 P.T, HasDerivAt (residual P s m) (residualRate P s m t) t) ∧
    residual P s m 0 = 0 := by
  have hc (n : ℕ) (B : Power.Kernel n) :
      ContinuousOn (fun z => B.clock s (P.u z)) (Icc 0 P.T) :=
    (B.clock_cont N.strength).comp_continuousOn N.ordinary.1
  refine ⟨(((hc _ Power.elapsed).sub (continuousOn_id' _)).div_const _).sub
    (continuousOn_const.mul ((hc _ Power.first).sub (continuousOn_const.mul (hc _ Power.third)))),
    ?_,by simp [residual,N.rest,Power.Kernel.clock_zero]⟩
  intro t ht
  exact (((N.along Power.elapsed ht).sub (hasDerivAt_id' t)).div_const (P.ε^3)).sub
    (((N.along Power.first ht).sub ((N.along Power.third ht).const_mul 2)).const_mul (m/s))

lemma correction_value (hs : 0 < s) (lam c : ℝ) :
    -(quad lam c / s * (Power.first.value s - 2 * Power.third.value s)) =
      11 * π * lam * (3*c^2-1) / (64 * s * √(2*s)) := by
  unfold quad
  linear_combination ((3*c^2-1)/2) * Power.correction_value hs lam

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

lemma tail_zero {n : ℕ} (B : Power.Kernel n) :
    Tendsto (fun i => (B.value s - B.clock s ((p i).u (p i).T)) / (p i).ε^3)
      L (𝓝 0) := by
  have hs := A.strength
  have := A.grav
  have := A.angle.1
  have := A.sine
  have hp : 0 < s*d / (3*lam*c*d * √(2/s) * (5*π/32)) := by positivity
  have hv := ((tendsto_const_nhds (x := 4*s/3)).div A.scaled_speed hp.ne').div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp A.speed_top)
  refine tendsto_const_nhds.squeeze' hv ?_ ?_
  · filter_upwards [A.near] with i N
    exact div_nonneg (sub_nonneg.mpr (B.clock_le hs _)) (pow_nonneg N.small.le _)
  filter_upwards [A.near,A.speed_top.eventually (eventually_gt_atTop (0:ℝ))] with i N hu
  refine (div_le_div_of_nonneg_right (B.tail_bound hs hu) (pow_nonneg N.small.le 3)).trans ?_
  simp only [Function.comp_apply,Pi.div_apply]
  exact le_of_eq (by ring)

lemma residual_zero (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => residual (p i) s (quad lam c) (p i).T) L (𝓝 0) := by
  apply A.weighted_test (y := fun i => residual (p i) s (quad lam c))
    (dy := fun i => residualRate (p i) s (quad lam c))
    (A.near.mono fun _ N => N.residual_law _)
  intro x hx
  apply A.by_refinement hx
  intro l z r h hl B
  have h₁ := B.rate_change (fun δ hδ => (hc δ hδ).filter_mono hl)
  have h₂ := B.radius_lim.mul (((B.moment_lim (by decide : (1:ℕ) ≠ 0)).sub
    ((B.moment_lim (by decide : (3:ℕ) ≠ 0)).const_mul 2)).const_mul (quad lam c / s))
  have ht := h₁.sub h₂
  rw [pow_one,sub_self] at ht
  apply ht.congr'
  filter_upwards with i
  rw [← mul_sub]
  rfl

/-- A more axial release delays alignment to cubic order. A more transverse
release advances it. At 3c²=1 the difference is little-o of ε³. -/
theorem time_correction
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => ((p i).T - π / (2 * √(2*s))) / (p i).ε^3) L
      (𝓝 (11 * π * lam * (3*c^2-1) / (64 * s * √(2*s)))) := by
  have ht := ((A.at_end Power.first).sub ((A.at_end Power.third).const_mul 2)).const_mul
    (quad lam c / s)
  have h := (ht.neg.sub (A.residual_zero hc)).sub (A.tail_zero Power.elapsed)
  rw [sub_zero,sub_zero,correction_value A.strength] at h
  apply h.congr'
  filter_upwards with i
  rw [Power.time_value A.strength]
  unfold residual
  ring

end Family

end ThreeBody.Release.Oblique
