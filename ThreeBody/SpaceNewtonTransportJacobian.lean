module

public import ThreeBody.SpaceNewtonTransportTransfer

/-! # Newtonian derivative and its quadratic remainder along a line. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}

def variation (u v : E) : E :=
  (‖u‖^3)⁻¹ • v - (3*⟪u,v⟫/‖u‖^5) • u

def curvature (u v : E) : E :=
  ((15*⟪u,v⟫^2-3*‖v‖^2*‖u‖^2)/‖u‖^7) • u - (6*⟪u,v⟫/‖u‖^5) • v

variable {f : ℝ → E}

lemma length_deriv (hf : HasDerivAt f v x) (hp : 0 < ‖f x‖) :
    HasDerivAt (fun y => ‖f y‖) (⟪f x,v⟫/‖f x‖) x := by
  have h := hf.norm_sq.sqrt (show ‖f x‖^2 ≠ 0 by positivity)
  have he : 2*⟪f x,v⟫/(2*‖f x‖) = ⟪f x,v⟫/‖f x‖ := by field_simp
  simpa only [Real.sqrt_sq (norm_nonneg _),he] using h

lemma deriv_pull (hf : HasDerivAt f v x) (hp : 0 < ‖f x‖) :
    HasDerivAt (fun y => pull (f y)) (variation (f x) v) x := by
  have h := (((length_deriv hf hp).pow 3).inv
    (show ‖f x‖^3 ≠ 0 by positivity)).smul hf
  have he : -(↑(3:ℕ)*‖f x‖^(3-1:ℕ)*(⟪f x,v⟫/‖f x‖))/(‖f x‖^3)^2 =
      -(3*⟪f x,v⟫/‖f x‖^5) := by norm_num; field_simp
  simp only [Pi.inv_apply,Pi.pow_apply,he,neg_smul,←sub_eq_add_neg] at h
  exact h

lemma deriv_variation (hf : HasDerivAt f v x) (hp : 0 < ‖f x‖) :
    HasDerivAt (fun y => variation (f y) v) (curvature (f x) v) x := by
  have he := hasDerivAt_const x v
  have h₁ := (((length_deriv hf hp).pow 3).inv
    (show ‖f x‖^3 ≠ 0 by positivity)).smul he
  have h₂ := (((hf.inner ℝ he).const_mul 3).div ((length_deriv hf hp).pow 5)
    (show ‖f x‖^5 ≠ 0 by positivity)).smul hf
  have d₁ : -(↑(3:ℕ)*‖f x‖^(3-1:ℕ)*(⟪f x,v⟫/‖f x‖))/(‖f x‖^3)^2 =
      -(3*⟪f x,v⟫/‖f x‖^5) := by norm_num; field_simp
  have d₂ : (3*‖v‖^2*‖f x‖^5-3*⟪f x,v⟫*(↑(5:ℕ)*‖f x‖^(5-1:ℕ)*
      (⟪f x,v⟫/‖f x‖)))/(‖f x‖^5)^2 =
      -((15*⟪f x,v⟫^2-3*‖v‖^2*‖f x‖^2)/‖f x‖^7) := by
    norm_num
    field_simp
    ring
  have d := h₁.sub h₂
  simp only [Pi.inv_apply,Pi.pow_apply,Pi.div_apply,smul_zero,zero_add,
    inner_zero_right,real_inner_self_eq_norm_sq,d₁,d₂] at d
  have ht : (-(3*⟪f x,v⟫/‖f x‖^5)) • v -
      ((3*⟪f x,v⟫/‖f x‖^5) • v +
       (-((15*⟪f x,v⟫^2-3*‖v‖^2*‖f x‖^2)/‖f x‖^7)) • f x) =
       curvature (f x) v := by unfold curvature; module
  rw [ht] at d
  exact d

end Transport

end Newton

end ThreeBody.Space
