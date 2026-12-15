module

public import ThreeBody.SpaceFlyoutKickTide

/-! # Physical-time torque and the first correction to the exterior work -/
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
open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma far_cubic (ht : 0 ≤ t) :
    |drive (f t) * rho mass f t^3 - 36/25*lengthAt f t^2| ≤ 11/100000 := by
  have hr := g.out_bound ht
  have hh := g.tail.apart ht
  have he := (model hh hr (g.middle ht)).tidal
  have hd := product_error (g.positive ht).le (g.close_base ht) (g.middle ht)
    (g.close_axis ht) (face_norm (g.far ht)) rfl
  change |drive (f t) * size (f t)^3 - 36/25*lengthAt f t^2| ≤ _
  rw [scaled hh (g.far ht)]
  generalize factorQ (plus (f t)) (minus (f t)) = b at he ⊢
  change |orientation _ (face (Flyout.offset mass (f t))) - _| ≤ _ at hd
  generalize orientation (pair (f t)) (face (Flyout.offset mass (f t))) = w at hd ⊢
  have hb : |b| ≤ 301/100 := by
    rw [abs_le];constructor <;>linarith only [(abs_le.mp he).1,(abs_le.mp he).2]
  rw [show w*b - 36/25*lengthAt f t^2 =
    (w-12/25*lengthAt f t^2)*b+12/25*lengthAt f t^2*(b-3) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 12/25*lengthAt f t^2 by positivity)]
  have hx : lengthAt f t ≤ 11/10 := g.middle ht
  have hq := pow_le_pow_left₀ (g.positive ht).le hx 2
  exact (add_le_add (mul_le_mul hd hb (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 12/25)) he
      (abs_nonneg _) (by norm_num))).trans (by norm_num)

lemma work (ht : 0 ≤ t) :
    |radialSpeed mass f t^2 - p^2 + 6*(1/500 - 1/rho mass f t)| ≤ 1/100000 := by
  have h := abs_le.mp (g.binding_shift ht)
  simp only [RadialPhase.instant,weight,gravity,
    show innerMass mass = 1/2 by norm_num [mass,innerMass],
    g.start_speed,norm_smul_of_nonneg (zero_le_one.trans g.fast),axis_norm,mul_one] at h
  have h' (u : ℝ) (hu : 0 ≤ u) :
      |outside mass (f u) - 1/rho mass f u| ≤ 1/100000000 :=
    deviation (g.tail.apart hu) (g.out_bound hu) (g.middle hu)
  have h₁ := h' 0 le_rfl
  rw [initial_radius g.run] at h₁
  have hx := abs_le.mp h₁
  have hy := abs_le.mp (h' _ ht)
  have hz := abs_le.mp (g.slow_cross ht)
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
