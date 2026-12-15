module

public import ThreeBody.SpatialKeplerFrame
public import ThreeBody.SpatialKeplerTurn

/-! # Rotations preserve the lifted frame and the eccentricity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {A B : E} {m l : ℝ}

lemma height_preserved (m l s : ℝ) :
    (turn m l s)^2+(side m l s)^2=m^2+l^2 := by
  rw [turn,side]
  simp only [smul_eq_mul]
  linear_combination (m^2+l^2)*Real.sin_sq_add_cos_sq s

lemma Frame.turning (h : Frame A B m l) (s : ℝ) :
    Frame (turn A B s) (side A B s) (turn m l s) (side m l s) := by
  constructor
  · simp only [turn,smul_eq_mul,norm_add_sq_real,norm_smul,real_inner_smul_left,
      real_inner_smul_right,Real.norm_eq_abs,mul_pow,sq_abs]
    linear_combination (cos s)^2*h.first + (sin s)^2*h.second +
      (2*cos s*sin s)*h.perp + Real.sin_sq_add_cos_sq s
  · simp only [side,smul_eq_mul,norm_add_sq_real,norm_smul,real_inner_smul_left,
      real_inner_smul_right,Real.norm_eq_abs,mul_pow,sq_abs]
    linear_combination (sin s)^2*h.first + (cos s)^2*h.second -
      (2*cos s*sin s)*h.perp + Real.sin_sq_add_cos_sq s
  simp only [turn,side,smul_eq_mul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm A B]
  linear_combination -(cos s*sin s)*h.first + (cos s*sin s)*h.second +
    (cos s^2-sin s^2)*h.perp

lemma Frame.closed {F G : ℝ → E} {p q : ℝ → ℝ}
    (h : ∀ᶠ t in atTop, Frame (F t) (G t) (p t) (q t))
    (ha : Tendsto F atTop (𝓝 A)) (hb : Tendsto G atTop (𝓝 B))
    (hm : Tendsto p atTop (𝓝 m)) (hl : Tendsto q atTop (𝓝 l)) :
    Frame A B m l := by
  constructor
  · exact tendsto_nhds_unique ((ha.norm.pow 2).add (hm.pow 2))
      (tendsto_const_nhds.congr' (h.mono fun _ ht => ht.first.symm))
  · exact tendsto_nhds_unique ((hb.norm.pow 2).add (hl.pow 2))
      (tendsto_const_nhds.congr' (h.mono fun _ ht => ht.second.symm))
  exact tendsto_nhds_unique ((ha.inner hb).add (hm.mul hl))
    (tendsto_const_nhds.congr' (h.mono fun _ ht => ht.perp.symm))

lemma Frame.transverse (h : Frame A B m l) :
    ‖(1-l) • A + m • B‖^2 = (1-l)^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linear_combination (1-l)^2*h.first + m^2*h.second + (2*(1-l)*m)*h.perp

end Tidal.Scattering

end ThreeBody.Space
