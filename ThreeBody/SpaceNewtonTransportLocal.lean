module

public import ThreeBody.SpaceNewtonTransportForcing

/-! # Local force control for the error remaining after signed transport. -/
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

lemma sum_three {a b c : Triple3} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) (hc : ‖c‖ ≤ z) :
    ‖a + b + c‖ ≤ x+y+z :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

set_option maxHeartbeats 620000 in
theorem bound (hl : L.Matches M₀) (hn : Tight.Nearby L δ M)
    (hg : Tight.Valid L δ B₀ b.g) (h₀ : Starts b) (hp : Holds B₀ F)
    (hx : x ∈ Icc (0:ℝ) 1) (hh : ‖P - b.g.path x‖ ≤ (b.g.dq:ℝ)) :
    let ξ := diff B₀ F (parameter M L)
    ‖(b.g.span:ℝ)^2 • M.accel P - b.g.second x - responseDD b ξ x‖ ≤
      (source L δ b B₀:ℝ) + slope L b.g * ‖P - b.g.path x - response b ξ x‖ := by
  let ξ := diff B₀ F (parameter M L)
  let U := tangent M₀ (b.g.path x) (response b ξ x,parameter M L)
  have hm : (∑ j, ξ j • point (direction j)) = parameter M L :=
    (h₀.recovers _ _ _).2.2
  have hξ : ∀ i, |ξ i| ≤ (bounds B₀.eq B₀.ev δ i:ℝ) :=
    components hp.1 hp.2 (parameter_bound hn)
  have h := sum_bound hl hg hξ hm hx
  have hb := force_error hl hn (by exact_mod_cast hg.gap : 0 < (b.g.gap:ℝ))
    (hg.margin hx) hh (response b ξ x)
  have hw := mul_le_mul_of_nonneg_left hb (sq_nonneg (b.g.span:ℝ))
  rw [←Real.norm_of_nonneg (sq_nonneg (b.g.span:ℝ)),←norm_smul,
    Real.norm_of_nonneg (sq_nonneg (b.g.span:ℝ))] at hw
  have he := sum_three (reference_bound hl hg hx) hw h
  have eq : (b.g.span:ℝ)^2 • M.accel P - b.g.second x - responseDD b ξ x =
      ((b.g.span:ℝ)^2 • M₀.accel (b.g.path x) - b.g.second x) +
      (b.g.span:ℝ)^2 • (M.accel P - M₀.accel (b.g.path x) - U) +
      ((b.g.span:ℝ)^2 • U - responseDD b ξ x) := by
    rw [smul_sub,smul_sub]
    abel
  dsimp only
  rw [eq]
  apply he.trans_eq
  simp only [source,quadratic,slope,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_ofNat,hl.sum,rate,ξ]
  ring

lemma response_derivative (b : Bundle) (ξ : Axis → ℝ) (x : ℝ) :
    HasDerivAt (response b ξ) (responseD b ξ x) x ∧
    HasDerivAt (responseD b ξ) (responseDD b ξ x) x := by
  constructor
  · exact HasDerivAt.fun_sum (fun j _ => (curve_deriv b.g.scale (b.col j).pos x).const_smul (ξ j))
  exact HasDerivAt.fun_sum (fun j _ =>
    (curve_deriv b.g.scale (differentiate (b.col j).pos) x).const_smul (ξ j))

end Transport

end Newton

end ThreeBody.Space
