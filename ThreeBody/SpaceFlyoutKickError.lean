module

public import ThreeBody.SpaceFlyoutKickMain

/-! # A uniform error bound without assuming a lower inner separation -/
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
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

open RadialPhase (instant outside)
variable {R u F W j' : ℝ}
namespace Kick

def error (p : ℝ) := 19/100000 + 6/1000000*p^2

def adjustment (p R u A B D : ℝ) :=
  -(3*(u-p)*A/R)+3*p*(D-A)/R-12*p*u*B/R^2

lemma adjust_bound (hp : 1 ≤ p) (hr : 500 ≤ R) (hu : |u-p| ≤ 61/10000)
    (ha : |a| ≤ 3) (hb : |b| ≤ 1) (hd : |d-a| ≤ 1/10000000000) :
    |adjustment p R u a b d| ≤ 11/100000 + (49/1000000)*p^2 := by
  have hp' := zero_lt_one.trans_le hp
  have hr' : 0 < R := by linarith
  have ho : 0 ≤ u := by linarith only [hp,(abs_le.mp hu).1]
  have hc : u ≤ 101/100*p := by linarith only [hp,(abs_le.mp hu).2]
  have h₁ : |3*(u-p)*a/R| ≤ 11/100000 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos hr',abs_of_pos (by norm_num : (0:ℝ)<3),
      div_le_iff₀ hr']
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤3))
      ha (abs_nonneg _) (by norm_num)
    linarith only [hh,hr]
  have h₂ : |3*p*(d-a)/R| ≤ p^2/1000000000 := by
    rw [abs_div,abs_mul,abs_of_pos hr',abs_of_pos (by positivity : (0:ℝ)<3*p),div_le_iff₀ hr']
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*p by positivity),
      mul_le_mul_of_nonneg_left hr (sq_nonneg p),
      mul_le_mul_of_nonneg_left hp hp'.le,hp']
  have h₃ : |12*p*u*b/R^2| ≤ 1212/25000000*p^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 12*p*u),
      abs_of_nonneg (sq_nonneg R),div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 12*p*u by positivity),
      mul_le_mul_of_nonneg_left hc hp'.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr 2) (sq_nonneg p)]
  rw [adjustment,sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  apply (add_le_add (abs_add_le _ _) h₃).trans
  rw [abs_neg]
  linarith only [h₁,h₂,sq_nonneg p]

def totalError (p R u r w a b d c : ℝ) :=
  (w*R^3 - 36/25*r^2) - 9/10*(adjustRate p R u - 1) +
    3/25*(c+adjustment p R u a b d)

lemma total_bound (hu : |W*R^3-36/25*r^2| ≤ 11/100000)
    (hv : |adjustRate p R u - 1| ≤ 61/1000000) (hc : |c| ≤ 7/100000)
    (ha : |adjustment p R u a b d| ≤ 11/100000 + (49/1000000)*p^2) :
    |totalError p R u r W a b d c| ≤ error p := by
  rw [totalError,error,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  obtain ⟨h₇,h₈⟩ := abs_le.mp ha
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,sq_nonneg p]

end Kick

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
