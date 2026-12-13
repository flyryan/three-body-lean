module

public import ThreeBody.SpaceNewtonTransportProjection

/-! # Integer tests for one column on a directed edge. -/
@[expose] public section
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

def slopeZ (U V : Vec) (p q : Coeff) : Vec :=
  addV (mulV p V) (mulV q U)

def bend (U V : Vec) (p q : Coeff) : Coeff :=
  plus (mulZ (squareZ U) q) (times 3 (mulZ p (innerZ U V)))

lemma bend_eval (R : ℕ) (U V : Vec) (p q : Coeff) (x : ℝ) :
    ev (bend U V p q) x / (R:ℝ)^3 =
    ‖(R:ℝ)⁻¹ • vec U x‖^2 * (ev q x/R) +
      3*(ev p x/R)*⟪(R:ℝ)⁻¹ • vec U x,(R:ℝ)⁻¹ • vec V x⟫ := by
  rw [bend,plus_ev,mulZ_ev,times_ev,mulZ_ev,squareZ,size_eq,innerZ_eq,
    norm_smul,Real.norm_of_nonneg (by positivity),real_inner_smul_left,real_inner_smul_right]
  norm_num
  simp only [div_eq_mul_inv]
  ring

lemma slope_eval (R : ℕ) (U V : Vec) (p q : Coeff) (x : ℝ) :
    ((R:ℝ)^2)⁻¹ • vec (slopeZ U V p q) x =
    (ev p x/R) • ((R:ℝ)⁻¹ • vec V x) +
      (ev q x/R) • ((R:ℝ)⁻¹ • vec U x) := by
  rw [slopeZ,addV_eq,mulV_eq,mulV_eq,←inv_pow]
  simp only [div_eq_mul_inv]
  module

lemma one_column {V : Vec} (hr : 0 < R) (hd : 0 < d)
    (hu : d ≤ ‖(R:ℝ)⁻¹ • vec U x‖)
    (hv : ‖(R:ℝ)⁻¹ • vec V x‖ ≤ 2*ρ)
    (ha : ‖pull ((R:ℝ)⁻¹ • vec U x) - ((R:ℝ)^2)⁻¹ • vec (mulV p U) x‖ ≤ α)
    (hb : cost (bend U V p q) ≤ n) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖variation ((R:ℝ)⁻¹ • vec U x) ((R:ℝ)⁻¹ • vec V x) -
      ((R:ℝ)^2)⁻¹ • vec (slopeZ U V p q) x‖ ≤
      (4*ρ*α + n/(R:ℝ)^3)/d := by
  rw [mulV_eq,smul_smul,show ((R:ℝ)^2)⁻¹ * ev p x = ev p x/R * (R:ℝ)⁻¹ by
    rw [←inv_pow,div_eq_mul_inv]; ring,←smul_smul] at ha
  rw [slope_eval,show (4:ℝ)*ρ = 2*(2*ρ) by ring]
  apply projection_estimate hd hu hv ha
  rw [←bend_eval,abs_div,abs_of_nonneg (show 0 ≤ (R:ℝ)^3 by positivity)]
  exact div_le_div_of_nonneg_right ((ev_bound _ hx).trans (by exact_mod_cast hb))
    (by positivity)

def effect (g : Panel) (c : Column) : Lines :=
  let a := directed g.pos
  let f := directed c.pos
  (slopeZ a.1 f.1 g.poles.1 c.poles.1,
   slopeZ a.2.1 f.2.1 g.poles.2.1 c.poles.2.1,
   slopeZ a.2.2 f.2.2 g.poles.2.2 c.poles.2.2)

def curvCost (g : Panel) (c : Column) : ℕ :=
  let a := directed g.pos
  let f := directed c.pos
  max (cost (bend a.1 f.1 g.poles.1 c.poles.1))
    (max (cost (bend a.2.1 f.2.1 g.poles.2.1 c.poles.2.1))
      (cost (bend a.2.2 f.2.2 g.poles.2.2 c.poles.2.2)))

def poleFee (g : Panel) : ℚ :=
  (Swift.total g.scale g.pos g.poles:ℚ) / ((g.scale:ℚ)^8*g.gap^2)

def changeFee (g : Panel) (c : Column) (a : ℚ) : ℚ :=
  (4*((radius c.pos:ℚ)/g.scale)*a+(curvCost g c:ℚ)/(g.scale:ℚ)^3)/g.gap

end Transport

end Newton

end ThreeBody.Space
