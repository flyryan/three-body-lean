module

public import ThreeBody.ObliqueAllRate

/-! # The anisotropic cubic change of time, uniform in all nonflat initial directions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma Band.residual_law (N : Band P s K Tmax) (m : ℝ) :
    ContinuousOn (residual P s m) (Ico 0 P.T) ∧
    (∀ t ∈ Ioo 0 P.T, HasDerivAt (residual P s m) (residualRate P s m t) t) ∧
    residual P s m 0 = 0 := by
  have hc (n : ℕ) (B : Power.Kernel n) :
      ContinuousOn (fun z => B.clock s (P.u z)) (Ico 0 P.T) :=
    (B.clock_cont N.strength).comp_continuousOn N.uc
  refine ⟨(((hc _ Power.elapsed).sub (continuousOn_id' _)).div_const _).sub
    (continuousOn_const.mul ((hc _ Power.first).sub (continuousOn_const.mul (hc _ Power.third)))),
    ?_,by simp [residual,N.rest,Power.Kernel.clock_zero]⟩
  intro t ht
  exact (((N.along Power.elapsed ht).sub (hasDerivAt_id' t)).div_const (P.ε^3)).sub
    (((N.along Power.first ht).sub ((N.along Power.third ht).const_mul 2)).const_mul (m/s))


namespace Angle
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M : ℝ}
variable (A : Angle L p s lam K Tmax M c)
include A

variable {x : ι → ℝ}

lemma residual_zero (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ)
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => residual (p i) s (quad lam c) (x i)) L (𝓝 0) := by
  apply A.weighted_test (y := fun i => residual (p i) s (quad lam c))
    (dy := fun i => residualRate (p i) s (quad lam c)) hx
    (A.band.mono fun _ N => N.residual_law _)
  intro w hw
  apply A.by_pin hw
  intro l z r h q hl B
  have h₁ := B.time_rate_change (fun δ hδ => (hc δ hδ).filter_mono hl)
  have h₂ := B.a_lim.mul (((B.moment 0).sub
    ((B.moment 2).const_mul 2)).const_mul (quad lam c / s))
  have ht := h₁.sub h₂
  norm_num at ht
  apply ht.congr'
  filter_upwards with i
  rw [← mul_sub]
  rfl

lemma time_correction (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => ((p i).T - π / (2 * √(2*s))) / (p i).ε^3) L
      (𝓝 (11 * π * lam * (3*c^2-1) / (64 * s * √(2*s)))) := by
  obtain ⟨x,hx⟩ := A.select_probe
  have ht := (Power.first.clock_limit A.strength).comp (A.speed_top hx)
  have hu := (Power.third.clock_limit A.strength).comp (A.speed_top hx)
  have hv := (ht.sub (hu.const_mul 2)).const_mul (quad lam c/s)
  have hh := ((hv.neg.sub (A.residual_zero hc (hx.mono fun _ h => h.inside))).sub
    (A.tail_zero Power.elapsed hx)).sub (A.early_error hx)
  simp only [sub_zero,correction_value A.strength] at hh
  apply hh.congr'
  filter_upwards with i
  rw [Power.time_value A.strength]
  simp only [Function.comp_apply,residual]
  ring

end Angle

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

/-- Uniform convergence for arbitrary sequences or filters of angles. The
leading radial tide vanishes at the two cosines whose square is one third. -/
theorem time_correction (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => ((p i).T - π / (2 * √(2*s))) / (p i).ε^3 -
      11 * π * lam * (3*(p i).C 0^2-1) / (64 * s * √(2*s))) L (𝓝 0) := by
  apply A.by_angle
  intro l c hl B
  have hv := B.time_correction (fun δ hδ => (hc δ hδ).filter_mono hl)
  have hh := ((((B.initial.pow 2).const_mul 3).sub_const 1).const_mul
    (11*π*lam)).div_const (64*s*√(2*s))
  simpa only [sub_self] using hv.sub hh

end Window

end ThreeBody.Release.Oblique
