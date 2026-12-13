module

public import ThreeBody.SpaceNewtonTransportWeights

/-! # A rational uniform bound for one proposed impulse response. -/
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

def finishFee (L : Law) (g : Panel) (p₀ : ℚ) (model₀ : Lines) (i : Axis) (c : Column) : ℚ :=
  g.span^2*(L.total*changeFee g c p₀+2*p₀) +
  bill (clear (L.timeScale g.span)) (paramWeights g.span (direction i)) g.scale
    (effect g c) (differentiate (differentiate c.pos)) model₀

lemma dir_le (j : Axis) (i : Fin 3) : |point (direction j) i| ≤ 1 := by
  simp [point,direction]
  split <;> norm_num

lemma tangent_bound (hl : L.Matches M₀) (hr : 0 < g.scale) (hd : 0 < g.gap)
    (hp : Apart (curve g.scale g.pos x) g.gap)
    (ha : ‖pulls (curve g.scale g.pos x) - scaled g.scale (model g.pos g.poles) x‖ ≤ (r:ℝ))
    (hx : x ∈ Icc (0:ℝ) 1) (c : Column) (i : Axis) :
    ‖tangent M₀ (curve g.scale g.pos x) (curve g.scale c.pos x,point (direction i)) -
      (gravity M₀ (scaled g.scale (effect g c) x) +
       load (point (direction i)) (scaled g.scale (model g.pos g.poles) x))‖ ≤
      (L.total:ℝ) * (changeFee g c r:ℝ) + 2*r := by
  have he := gravity_lip M₀ (change_estimate hr hd hp ha hx c)
  have hg := load_bound (dir_le i) ha
  rw [←load_sub, mul_one] at hg
  rw [hl.sum]
  simp only [tangent,LinearMap.coe_mk,AddHom.coe_mk]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add he hg)

theorem column_bound (hl : L.Matches M₀) (hr : 0 < g.scale) (hd : 0 < g.gap)
    (hp : Apart (curve g.scale g.pos x) g.gap)
    (ha : ‖pulls (curve g.scale g.pos x) - scaled g.scale (model g.pos g.poles) x‖ ≤ (r:ℝ))
    (hx : x ∈ Icc (0:ℝ) 1) (c : Column) (i : Axis) :
    ‖(g.span:ℝ)^2 • tangent M₀ (curve g.scale g.pos x)
        (curve g.scale c.pos x,point (direction i)) -
        curve g.scale (differentiate (differentiate c.pos)) x‖ ≤
      (finishFee L g r (model g.pos g.poles) i c:ℝ) := by
  have h := bill_bound hr (hl.weights g.span) (effect g c)
    (differentiate (differentiate c.pos)) (model g.pos g.poles) (direction i) hx
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((g.span:ℝ)^2 •
    (gravity M₀ (scaled g.scale (effect g c) x) +
      load (point (direction i)) (scaled g.scale (model g.pos g.poles) x))) _).trans
  simp only [finishFee,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  apply add_le_add _ h
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (tangent_bound hl hr hd hp ha hx c i) (sq_nonneg _)

end Transport

end Newton

end ThreeBody.Space
