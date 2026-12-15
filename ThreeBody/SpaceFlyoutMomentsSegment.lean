module

public import ThreeBody.SpaceFlyoutMomentsForecast

/-! # Impulse bounds from a local exterior interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
variable {L U : ℝ}

lemma flux_bounds {W : ℝ} (hl : 0 < L) (hm : U^3 ≤ 2*L^3)
    (h : L ≤ R ∧ R ≤ U)
    (hw : |W*R^3-36/25*r^2| ≤ 16/100000) (hc : |c| ≤ 7/100000) :
    89967/100000 ≤ U^3*W + 3/25*(15/2-12*r^2+c) ∧
    L^3*W + 3/25*(15/2-12*r^2+c) ≤ 90017/100000 := by
  have hr := hl.trans_le h.1
  have h₁ := pow_le_pow_left₀ (by positivity) h.1 3
  have h₂ := pow_le_pow_left₀ hr.le h.2 3
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  rcases le_total 0 W with hW|hW
  · constructor <;> linarith only [hw₁,hw₂,hc₁,hc₂,
      mul_le_mul_of_nonneg_right h₁ hW,mul_le_mul_of_nonneg_right h₂ hW]
  have he : U^3 ≤ 2*R^3 :=
    by linarith only [h₁,hm]
  constructor
  · linarith only [mul_le_mul_of_nonpos_right he hW,hw₁,hc₁,sq_nonneg r]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ L^3 by positivity)
    hW,sq_nonneg r,hc₂]


lemma short_density (hk : |k| ≤ 1/100000) (hl : 0 < L) (hm : U^3 ≤ 2*L^3)
    (htail : L ≤ track F (F.tick n)) (hhead : track F (F.tick (n+1)) ≤ U)
    (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    89967/100000 ≤ density F U s ∧
    density F L s ≤ 90017/100000 := by
  have hh := (F.tick_nonneg n).trans hs.1
  exact flux_bounds hl hm
    ⟨htail.trans (track_grows F (F.tick_nonneg n) hs.1),(track_grows F hh hs.2).trans hhead⟩
    (scaled_torque F.trial hk (F.ray.nonneg hh)) (data F hk hh).error

lemma bracket_pulse (hk : |k| ≤ 1/100000) (hl : 0 < L) (hm : U^3 ≤ 2*L^3)
    (htail : L ≤ track F (F.tick n)) (hhead : track F (F.tick (n+1)) ≤ U) :
    89967/100000*(F.date (n+1)-F.date n) ≤
      U^3*(Slow.measure (n+1) p k - Slow.measure n p k) ∧
    L^3*(Slow.measure (n+1) p k - Slow.measure n p k) ≤
      90017/100000*(F.date (n+1)-F.date n) := by
  have ht := (F.ticks (Nat.lt_succ_self n)).le
  have h₁ := increase (p₀:=fun t =>
      corrected F U t-89967/100000*F.α t) ht (by
    intro t h
    have hs := (F.tick_nonneg n).trans h.1
    have hα : HasDerivAt F.α (F.radius t) t := F.ray.rate t hs
    refine ⟨_,(corrected_rate F _ hs).sub (hα.const_mul _),?_⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (short_density F hk hl hm htail hhead h).1 (F.size hs).1))
  have h₂ := increase (p₀:=fun t =>
      90017/100000*F.α t-corrected F L t) ht (by
    intro t h
    have hs := (F.tick_nonneg n).trans h.1
    have hα : HasDerivAt F.α (F.radius t) t := F.ray.rate t hs
    refine ⟨_,(hα.const_mul _).sub (corrected_rate F _ hs),?_⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (short_density F hk hl hm htail hhead h).2 (F.size hs).1))
  rw [corrected_at,corrected_at] at h₁ h₂
  rw [mul_sub (U^3),mul_sub (L^3)]
  unfold Sweep.date at *
  constructor <;> linarith only [h₁,h₂]

end Tidal.Shooting.Moments

end ThreeBody.Space
