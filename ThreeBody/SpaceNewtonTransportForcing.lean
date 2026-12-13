module

public import ThreeBody.SpaceNewtonTransportPrice

/-! # The residual of the full linear combination of impulses. -/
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

lemma combine_error {f u : Axis → Triple3} {ξ : Axis → ℝ} {fees cap : Axis → ℚ}
    (ha : ∀ j, |ξ j| ≤ (cap j:ℝ)) (he : ∀ j, ‖x • f j - u j‖ ≤ (fees j:ℝ)) :
    ‖x • (∑ j, ξ j • f j) - ∑ j, ξ j • u j‖ ≤ ((∑ j, cap j * fees j:ℚ):ℝ) := by
  rw [Finset.smul_sum,←Finset.sum_sub_distrib,Rat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [smul_comm,←smul_sub,norm_smul,Real.norm_eq_abs,Rat.cast_mul]
  exact mul_le_mul (ha j) (he j) (norm_nonneg _) ((abs_nonneg _).trans (ha j))

theorem sum_bound (hl : L.Matches M₀) (hg : Tight.Valid L δ B₀ b.g)
    (hξ : ∀ i, |ξ i| ≤ (bounds B₀.eq B₀.ev δ i:ℝ))
    (hm : (∑ j, ξ j • point (direction j)) = μ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(b.g.span:ℝ)^2 • tangent M₀ (b.g.path x) (response b ξ x,μ) -
      responseDD b ξ x‖ ≤ (sumFee L δ b B₀:ℝ) := by
  have h₁ : b.g.gap ≤ b.g.gap + 2*b.g.dq :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) hg.dq)
  have ha := pole_estimate hg.scale hg.gap h₁ hg.clear hx
  have hp := (hg.margin hx).weaken (d := (b.g.gap:ℝ))
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hg.dq)))
  rw [←hm,response,tangent_sum,responseDD]
  exact combine_error hξ (fun j => column_bound hl hg.scale hg.gap hp ha hx (b.col j) j)

lemma reference_bound (hl : L.Matches M₀) (hg : Tight.Valid L δ B₀ g)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(g.span:ℝ)^2 • M₀.accel (g.path x) - g.second x‖ ≤
      (Tight.error L 0 g (Tight.squares g):ℝ) := by
  have h₁ : g.gap ≤ g.gap + 2*g.dq :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) hg.dq)
  have hh := Tight.discrepancy_le hl g 0
  rw [mul_zero,zero_div,mul_zero,add_zero] at hh
  exact (discrepancy_bound hl hg.scale hg.gap h₁ hg.clear hx g.span
    (differentiate (differentiate g.pos))).trans (Rat.cast_le.mpr hh)

end Transport

end Newton

end ThreeBody.Space
