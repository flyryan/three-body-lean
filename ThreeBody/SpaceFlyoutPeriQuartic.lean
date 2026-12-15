module

public import ThreeBody.SpaceFlyoutPeriBranches

/-! # The exceptional limiting distances follow a fourth-power law -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
open Pass

lemma leading {X V Y : ℕ → ℝ} {b₀ : ℝ}
    (hv : Tendsto V atTop (𝓝 0))
    (hh : Tendsto (fun n => X n * V n) atTop (𝓝 b₀))
    (hy : ∀ n, (V n)^2/4 ≤ Y n ∧ Y n - (V n)^2/4 ≤ 1/15*(V n)^4) :
    Tendsto (fun n => (X n)^2 * Y n) atTop (𝓝 (b₀^2/4)) := by
  have h₁ := (hh.pow 2).div_const (4:ℝ)
  have h₂ := h₁.add (((hh.pow 2).mul (hv.pow 2)).div_const 15)
  rw [zero_pow (by decide),mul_zero,zero_div,add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_
  · intro n;dsimp only
    linarith only [mul_le_mul_of_nonneg_left (hy n).1 (sq_nonneg (X n))]
  · intro n;dsimp only
    linarith only [mul_le_mul_of_nonneg_left (hy n).2 (sq_nonneg (X n))]

variable (g : Curve φ)

theorem spin_limit : Tendsto g.finalSpin atTop (𝓝 0) := by
  have hh := g.limit.continuous _ (abs_le.mp g.result.1)
  have ht := g.accumulates
  have hv : Tendsto g.contact atTop (𝓝[Icc (-(1/100)) (1/100)] g.tuned) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => abs_le.mp (g.index n).1⟩
  have h : Tendsto g.finalSpin atTop (𝓝 (target (φ g.tuned) g.tuned)) := hh.tendsto.comp hv
  rwa [g.result.2] at h

theorem scaled {X : ℕ → ℝ} {b₀ : ℝ}
    (hh : Tendsto (fun n => X n * g.finalSpin n) atTop (𝓝 b₀)) :
    Tendsto (fun n => (X n)^2 * exceptional g n) atTop (𝓝 (b₀^2/4)) := by
  refine leading (spin_limit g) hh fun n => ?_
  obtain ⟨F⟩ := g.pull (g.index n).1
  exact ⟨(late_value F).peri.range.1,(late_value F).peri.correction.2⟩

theorem fourth :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^4 * exceptional g n) atTop (𝓝 B) := by
  obtain ⟨b,hb,hh⟩ := g.coefficient
  have he := scaled g (X:=fun n => ((n:ℝ)+1)^2) hh
  exact ⟨b^2/4,by positivity,by simpa only [←pow_mul] using he⟩

theorem vanishes : Tendsto (exceptional g) atTop (𝓝 0) := by
  have hh := scaled g (X:=fun _ => 1) (b₀:=0) (by simpa only [one_mul] using spin_limit g)
  simpa using hh

theorem exact_coefficient (F : Sweep (φ g.tuned) g.tuned)
    (hr : Average.Realization (φ g.tuned) g.tuned e F.D F.f a) :
    ∃ P : ℝ, 0 < P ∧ Tendsto (fun n => F.date n / ((n:ℝ)+1)) atTop (𝓝 P) ∧
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^4 * exceptional g n) atTop (𝓝 (a/P^4)) := by
  obtain ⟨P,hp,hv,ht⟩ := g.limiting_period F hr
  refine ⟨P,hp,hv,?_⟩
  have hh := scaled g (X:=fun n => ((n:ℝ)+1)^2) ht
  rw [div_pow,mul_pow,Real.sq_sqrt hr.positive.le,
    show (2:ℝ)^2*a/(P^2)^2/4 = a/P^4 by ring] at hh
  simpa only [←pow_mul] using hh

end Tidal.Shooting.Depth

end ThreeBody.Space
