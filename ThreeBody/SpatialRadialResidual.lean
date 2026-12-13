module

public import ThreeBody.SpatialRadialGain
public import ThreeBody.DriftingCenter
public import ThreeBody.ReleaseCompact

/-! # A vanishing excess means every velocity scales with position -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

lemma residual_value (M : Masses) (Q V : Triple3) (a : ℝ) :
    M.spread (V-a • Q) = M.spread V - 2*a*M.relative Q V + a^2*M.spread Q := by
  have he (u v x y : E) : u - a • x - (v - a • y) = u-v - a • (x-y) := by module
  have h (v x : E) :
      ⟪v - a • x,v - a • x⟫ = ⟪v,v⟫ - 2*a*⟪x,v⟫ + a^2*⟪x,x⟫ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm v x]
    ring
  simp only [Masses.spread,Masses.relative,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,he,h]
  ring

lemma residual_energy (hi : 0 < M.spread Q) (V : Triple3) :
    M.spread (V - (M.relative Q V / M.spread Q) • Q) =
      excess (M.spread Q) (M.relative Q V) (M.spread V) := by
  rw [residual_value,excess,speed,div_pow,div_pow,Real.sq_sqrt hi.le]
  field_simp
  ring

lemma centered_null (hv : M.center V = 0) (hs : M.spread V = 0) : V = 0 := by
  by_contra hn
  have h := mul_pos (least_pos M) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  exact h.not_ge ((speed_lower M hv).trans_eq hs)

theorem velocity_fit (H : Run M e z) (hc : Clear z t)
    (hg : excess (inertia M (z t)) (radial (z t)) (M.spread (vel M (z t))) = 0) :
    vel M (z t) = (radial (z t)/inertia M (z t)) • pos M (z t) := by
  have hh := residual_energy (M := M) (Q := pos M (z t)) (inertia_pos H t) (vel M (z t))
  rw [(H.valid t).radial_eq hc] at hh
  apply sub_eq_zero.mp
  apply centered_null (M := M) _ (hh.trans hg)
  have hs (b : ℝ) (v : Triple3) : M.center (b • v) = b • M.center v := by
    simp only [Masses.center,Prod.smul_fst,Prod.smul_snd]
    module
  rw [center_sub,vel_center,hs,(H.valid t).center,smul_zero,sub_zero]

end RadialTime

end Horizon

end ThreeBody.Space
