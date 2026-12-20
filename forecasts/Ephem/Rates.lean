module

public import Ephem.Energy

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

variable {J:ℝ}
structure Rates (M:Masses) (f:ℝ→Triple3) (T t A l h n σ:ℝ) : Prop where
  root : ∀ s∈Icc T t,energyRoot M f s ≤ A
  size : energyRoot M f t^2∈Icc l h
  mean : ∀ s∈Icc T t,|Scattering.clock M f s-n|≤σ

lemma square_bounds (a:B.Arc f T t) (p:Cost B (f T) (deriv f T) U J)
    (low:l≤ -2*corrected M (f T) (deriv f T)-2*(J/B.gap (f T)^3))
    (high : -2*corrected M (f T) (deriv f T)+2*(J/B.gap (f T)^3)≤h):
    energyRoot M f t^2∈Icc l h:=by
  rw [e_id a]
  have y:=abs_le.mp (p.stable a)
  constructor <;> linarith only [y.1,y.2,low,high]

lemma rate_abs (hk:0<k) (hw:0<w) (q:w^2∈Icc l h)
    (h₁:0≤n+σ) (h₂:((n-σ)*k)^2≤l^3) (h₃:h^3≤((n+σ)*k)^2):
    |w^3/k-n|≤σ:=by
  have e₁:=(le_of_sq_le_sq (a:=(n-σ)*k) (b:=w^3) (by
    rw [show (w^3)^2=(w^2)^3 by ring]
    exact h₂.trans ((Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)).monotone q.1)) (by positivity))
  have e₂:=(le_of_sq_le_sq (a:=w^3) (b:=(n+σ)*k) (by
    rw [show (w^3)^2=(w^2)^3 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg _) q.2 3).trans h₃) (mul_nonneg h₁ hk.le))
  exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ hk).2 e₁],
    by linarith only [(div_le_iff₀ hk).2 e₂]⟩

theorem calibrated (a:B.Arc f T t) (p:Cost B (f T) (deriv f T) U J)
    (low:l≤ -2*corrected M (f T) (deriv f T)-2*(J/B.gap (f T)^3))
    (high : -2*corrected M (f T) (deriv f T)+2*(J/B.gap (f T)^3)≤h)
    (ha:0≤A) (hw:h≤A^2) (h₁:0≤n+σ) (h₂:((n-σ)*gm M)^2≤l^3)
    (h₃:h^3≤((n+σ)*gm M)^2):Rates M f T t A l h n σ:=by
  have c (s:ℝ) (hs:s∈Icc T t):=square_bounds (a.restrict hs) p low high
  exact ⟨fun s hs=>le_of_sq_le_sq ((c s hs).2.trans hw) ha,square_bounds a p low high,
    fun s hs=>rate_abs (gm_pos M) (state (a.restrict hs)).positive (c s hs) h₁ h₂ h₃⟩

end Ephem
