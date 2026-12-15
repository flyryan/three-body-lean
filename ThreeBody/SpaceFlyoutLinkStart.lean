module

public import ThreeBody.SpaceFlyoutLinkCarry

/-! # How the two launch parameters enter the comparison -/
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

lemma release_o (p k : ℝ) : (release p k).o = (-2:ℝ) • base := by
  unfold Point.o release
  dsimp only
  module

lemma square_gap (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) (hδ : |k-l| ≤ δ) :
    |k^2/2-l^2/2| ≤ δ/100 := by
  rw [← sub_div,sq_sub_sq,abs_div,abs_mul]
  have hh := mul_le_mul ((abs_add_le k l).trans (add_le_add hk hl)) hδ
    (abs_nonneg _) (by norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh]

lemma ready (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) (hd : 0 < δ)
    (hδ : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ) :
    0 < boxes 480 δ (release p k) (release q l) := by
  have hh := square_gap hk hl hδ
  have hw : ‖(release p k).w-(release q l).w‖ ≤ δ := by
    dsimp [release]
    rwa [← sub_smul,norm_smul,Tilt.normal_norm,mul_one,Real.norm_eq_abs]
  have he : |(release p k).h-(release q l).h| ≤ δ/100 := by
    dsimp [release]
    rwa [sub_sub_sub_cancel_right]
  have ha : ‖(release p k).a-(release q l).a‖ ≤ δ/100 := by
    dsimp [release]
    rwa [← sub_smul,norm_smul,Tilt.base_norm,mul_one,Real.norm_eq_abs,sub_sub_sub_cancel_right]
  have hv : ‖(release p k).v-(release q l).v‖ ≤ 3*δ := by
    dsimp [release]
    rwa [← sub_smul,norm_smul,Tilt.axis_norm,mul_one,Real.norm_eq_abs]
  have ho : -2*(release p k).h ≤ 4 := by
    dsimp [release]
    linarith only [sq_nonneg k]
  have hy : (release p k).y - (release q l).y = 0 := sub_self _
  rw [boxes,lt_min_iff,lt_min_iff,lt_min_iff,hy,norm_zero]
  unfold scale reserve metric
  rw [release_o,release_o,sub_self,norm_zero]
  refine ⟨⟨?_,by linarith only [hd,he]⟩,by linarith only [hd,hv],by linarith only [hd]⟩
  linarith only [sq_pos_of_pos hd, pow_le_pow_left₀ (norm_nonneg _) hw 2,
    pow_le_pow_left₀ (norm_nonneg _) ha 2,
    mul_le_mul_of_nonneg_right ho (sq_nonneg ‖(release p k).w-(release q l).w‖)]

theorem from_stream (g : Stream p k z₃) (h : Stream q l z₄)
    (h₁ : q ≤ p) (hd : 0 < δ) (hδ : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ) :
    Compare (slope q) δ z₃ z₄ := by
  have hh : slope q ≤ slope p := max_le_max le_rfl (by linarith only [h₁])
  refine ⟨slope_floor q,hd,?_,fun t ht => g.box t ht _ (slope_floor _) hh,
    fun t ht => h.box t ht _ (slope_floor _) le_rfl,g.motion,h.motion,h.slow⟩
  rw [g.start,h.start]
  exact ready g.small h.small hd hδ hp

end Slow

end Shooting
end Tidal

end ThreeBody.Space
