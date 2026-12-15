module

public import ThreeBody.SpaceFlyoutLinkPolar

/-! # Cancellation in the difference of two exterior pulls -/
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

open Newton.Transport (variation curvature)
variable {u v₀ w₀ u' x' y' : E}

variable {n : E}

def node (x y : E) (a : ℝ) := -y + a • x

def combine (a : ℝ) (x y : E) := pull (node x y (a-1)) - pull (node x y a)

lemma node_bound (hn : ‖n‖ = 1) (hx : ‖x‖ ≤ 2) (hy : b+2 ≤ ⟪n,y⟫) (ha : |a| ≤ 1) :
    b ≤ ‖node x y a‖ := by
  have hp := real_inner_le_norm n y
  rw [hn,one_mul] at hp
  have hs := norm_sub_norm_le (-y) (-(a • x))
  rw [norm_neg,norm_neg,sub_neg_eq_add,norm_smul,Real.norm_eq_abs] at hs
  exact le_trans (b := ‖y‖ - |a| * ‖x‖) (by
    linarith only [hy,hp,mul_le_mul ha hx (norm_nonneg _) zero_le_one]) hs

lemma line_height (hx : b ≤ ⟪n,x⟫) (hy : b ≤ ⟪n,y⟫) (ht : t ∈ Icc (0:ℝ) 1) :
    b ≤ ⟪n,line x y t⟫ := by
  rw [line,inner_add_right,real_inner_smul_right,inner_sub_right]
  linarith only [mul_le_mul_of_nonneg_left hx ht.1,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2)]

lemma outer_change (hb : 0 < b) (hn : ‖n‖ = 1) (hx : ‖x‖ ≤ 2)
    (hy : b+2 ≤ ⟪n,y⟫) (hy' : b+2 ≤ ⟪n,y'⟫) (ha : a ∈ Icc (0:ℝ) 1) :
    ‖combine a x y - combine a x y'‖ ≤ 6*‖x‖*‖y-y'‖/b^4 := by
  let m := fun t => node x (line y y' t) (a-1)
  let p := fun t => node x (line y y' t) a
  let z := -(y-y')
  have ht (t : ℝ) (hu : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => combine a x (line y y' t))
        (variation (m t) z - variation (p t) z) t := by
    have hd (c : ℝ) : HasDerivAt (fun t => node x (line y y' t) c) z t :=
      (line_rate y y' t).neg.add_const _
    have hm {c : ℝ} := node_bound (a:=c) hn hx (line_height hy hy' hu)
    exact (Newton.Transport.deriv_pull (hd (a-1)) (hb.trans_le (hm
        (abs_le.mpr (by constructor <;> linarith only [ha.1,ha.2]))))).sub
      (Newton.Transport.deriv_pull (hd a) (hb.trans_le (hm (by rw [abs_of_nonneg ha.1]; exact ha.2))))
  have hl (t : ℝ) (hu : t ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      b ≤ ‖line (m t) (p t) r‖ := by
    rw [show line (m t) (p t) r = node x (line y y' t) (a-r) by
      unfold m p line node;module]
    exact node_bound hn hx (line_height hy hy' hu)
      (abs_le.mpr (by constructor <;> linarith only [ha.1,ha.2,hr.1,hr.2]))
  have hv (t : ℝ) (hu : t ∈ Icc (0:ℝ) 1) :
      ‖variation (m t) z - variation (p t) z‖ ≤ 6*‖x‖*‖y-y'‖/b^4 := by
    have he := sharp_tensor hb (hl t hu) z
    rw [show m t - p t = -x by unfold m p node;module, norm_neg, show ‖z‖ = ‖y-y'‖ by
      unfold z;rw [norm_neg]] at he
    exact he.trans_eq (by ring)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun t => combine a x (line y y' t)) (f':=fun t => variation (m t) z - variation (p t) z)
    (fun t hu => (ht _ hu).hasDerivWithinAt) (fun t hu => hv t (Ico_subset_Icc_self hu))
  rwa [line_one,line_zero] at hh

end Slow

end Shooting
end Tidal

end ThreeBody.Space
