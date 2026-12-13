module

public import ThreeBody.SpaceNewtonTransportEngine

/-! # Initial residuals after the incident perturbation is subtracted. -/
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
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}
variable {ms : List Report} {cuts : Fin (ms.length+1) → ℚ}
  {ws : Fin ms.length → Surface.Ports} {bs : List Bundle}

def rest (b : Bundle) (z : Box) (F : ℝ → Triple3) (μ : E) (x : ℝ) :=
  positionError F b.g.path z.time b.g.span x - response b (diff z F μ) x
def restD (b : Bundle) (z : Box) (F : ℝ → Triple3) (μ : E) (x : ℝ) :=
  velocityError F b.g.tangent z.time b.g.span x - responseD b (diff z F μ) x
def restDD (M : Masses) (b : Bundle) (z : Box) (F : ℝ → Triple3) (μ : E) (x : ℝ) :=
  forceError M F b.g.second z.time b.g.span x - responseDD b (diff z F μ) x

lemma initial_q (h₀ : Starts b) (hr : 0 < b.g.scale) (z : Box)
    (F : ℝ → Triple3) (μ : E) (L : Law) (δ : ℚ) :
    ‖rest b z F μ 0‖ < ((proposal L δ b z).a:ℝ) := by
  have e := delta_ok z.q (initial b.g.scale 1 b.g.pos)
  rw [initial_ok,Rat.cast_one,inv_one,one_smul] at e
  rw [rest,diff,(h₀.recovers _ _ _).1,positionError,mul_zero,add_zero,
    sub_sub_sub_cancel_left]
  simp only [proposal,Panel.qStart,pin,zero_add,Rat.cast_add]
  exact e.trans_lt (lt_add_of_pos_right _ (Rat.cast_pos.mpr (by positivity)))

lemma initial_v (h₀ : Starts b) (hs : 0 < b.g.span) (z : Box)
    (F : ℝ → Triple3) (μ : E) (L : Law) (δ : ℚ) :
    ‖restD b z F μ 0‖ ≤ ((proposal L δ b z).b:ℝ) := by
  have ht : (b.g.span:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have ha := delta_ok z.v (initial b.g.scale b.g.span (differentiate b.g.pos))
  rw [initial_ok] at ha
  have hc : responseD b (diff z F μ) 0 =
      (b.g.span:ℝ) • (deriv F z.time - realize z.v) := by
    have he := (h₀.recovers (F z.time-realize z.q) (deriv F z.time-realize z.v) μ).2.1
    exact (inv_smul_eq_iff₀ ht).mp he
  rw [restD,hc,velocityError,mul_zero,add_zero,smul_sub,sub_sub_sub_cancel_left]
  simp only [proposal,Panel.vStart,pin,zero_add,Rat.cast_mul,Rat.cast_abs]
  have hh := mul_le_mul_of_nonneg_left ha (norm_nonneg (b.g.span:ℝ))
  rw [←norm_smul,smul_sub,smul_inv_smul₀ ht,Real.norm_eq_abs] at hh
  exact hh

lemma rest_continuous (b : Bundle) (z : Box) (μ : E) (hf : Continuous F) :
    Continuous (rest b z F μ) := by
  have hp : Continuous b.g.path := continuous_iff_continuousAt.mpr
    (fun x => (curve_deriv _ _ x).continuousAt)
  have hr : Continuous (response b (diff z F μ)) := continuous_iff_continuousAt.mpr
    (fun x => (response_derivative _ _ x).1.continuousAt)
  exact ((hf.comp (show Continuous (fun x : ℝ => (z.time:ℝ)+b.g.span*x) by
    fun_prop)).sub hp).sub hr

end Transport

end Newton

end ThreeBody.Space
