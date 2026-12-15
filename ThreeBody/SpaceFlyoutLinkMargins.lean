module

public import ThreeBody.SpaceFlyoutLinkSlack

/-! # Comparison functions on a ray of arbitrary duration -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

variable {z₁ z₂ : Point} {z₃ z₄ : ℝ → Point} {δ X : ℝ}

lemma grow (q δ t : ℝ) : HasDerivAt (fun s => scale (runway q s) δ) (9/500*q*δ) t := by
  have hh := ((runway_rate q t).div_const 25).mul_const δ
  convert! hh using 1
  ring

lemma budget_rate (hq : 1 ≤ q) (ht : 0 ≤ t) (δ : ℝ) :
    HasDerivAt (fun s => 3*δ/runway q s) (-(27/20*q*δ/runway q t^2)) t := by
  have hb : 0 < runway q t := lt_of_lt_of_le (by norm_num) (runway_floor hq ht)
  have hh := (hasDerivAt_const t (3*δ)).div (runway_rate q t) hb.ne'
  convert! hh using 1
  ring

lemma heat_budget (hq : 1 ≤ q) (ht : 0 ≤ t) (δ : ℝ) :
    HasDerivAt (fun s => reserve (runway q s) δ) (27/20*q*δ/runway q t^2) t := by
  have hh := (hasDerivAt_const t (9/500*δ)).sub (budget_rate hq ht δ)
  rw [zero_sub,neg_neg] at hh
  exact hh

lemma motion_budget (q δ t : ℝ) :
    HasDerivAt (fun s => 1/5*scale (runway q s) δ) (9/2500*q*δ) t := by
  convert! (grow q δ t).const_mul (1/5) using 1
  ring

lemma position_budget (q δ t : ℝ) :
    HasDerivAt (fun s => 13/5*runway q s*scale (runway q s) δ)
      (117/50*q*scale (runway q t) δ) t := by
  convert! ((runway_rate q t).const_mul (13/5)).mul (grow q δ t) using 1
  unfold scale;ring

lemma harmonic_budget (q δ t : ℝ) :
    HasDerivAt (fun s => (27/10*scale (runway q s) δ)^2)
      (6561/25000*q*scale (runway q t) δ*δ) t := by
  convert! ((grow q δ t).const_mul (27/10)).pow 2 using 1
  norm_num
  ring

lemma safe {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {m : ℝ → A} {u : ℝ → ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc (0:ℝ) t, ∃ w d, HasDerivAt m w s ∧ HasDerivAt u d s ∧ ‖w‖ ≤ d) :
    u 0 - ‖m 0‖ ≤ u t - ‖m t‖ := by
  have he := Burrau.displacement (m:=m) (g₀:=fun s => -u s) ht (by
    intro s hs
    obtain ⟨_,_,hw,hd,hb⟩ := h s hs
    exact ⟨_,_,hw,hd.neg,by rwa [neg_neg]⟩)
  linarith only [he,norm_sub_norm_le (m t) (m 0)]

end Slow

end Shooting
end Tidal

end ThreeBody.Space
