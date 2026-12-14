module

public import ThreeBody.SpaceNewtonSecChannels

/-! # Two-sided quantitative separation of the observed curves. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

variable {η T : ℚ} {ws : List Piece} {w₀ : Piece}
  {s₀ s₁ : State} {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
  {τ σ τ' σ' : Fin ts.length → ℝ}

variable {Q' V' : Triple3} {D' : Set ℝ}

open Recover
variable {h₇ : ts.length = 7} {a₀ a₁ : Index → ℝ} {i₁ i₂ : Index}

set_option maxHeartbeats 1500000 in
theorem ceiling : ∀ i : Index, tailCost (coefficients i) * 48009 ≤ 10*Seven.base :=
  by decide +kernel

lemma center_upper (i : Index) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(pickOutput i).center x - (pickOutput i).center y| ≤ (10 / 48009) * |x-y| := by
  have he := tail_lip (coefficients i) hy hx
  rw [← center_eval,← center_eval,← sub_mul,abs_mul,abs_of_pos Seven.base_pos] at he
  have hc : (tailCost (coefficients i):ℝ)*48009 ≤ 10*(Seven.base:ℝ) := by exact_mod_cast ceiling i
  apply (mul_le_mul_iff_left₀ Seven.base_pos).mp
  linarith only [he, mul_le_mul_of_nonneg_right hc (abs_nonneg (x-y))]

theorem Controls.upper (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hη : η ≤ 1/10^14) (i : Index) :
    |a₀ i - a₁ i| ≤ |2*x-2*y|/9600 := by
  have hd := h i
  rw [sub_sub_sub_comm] at hd
  have hh := (Rat.cast_le (K:=ℝ)).mpr hη
  push_cast at hh
  have ht := (abs_add_le _ _).trans (add_le_add hd (center_upper i hx hy))
  rw [sub_add_cancel] at ht
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (abs_nonneg (x-y)),abs_nonneg (x-y)]

/-- Each pair map is bi-Lipschitz in the physical multiplier 2x, with
the maximum norm on its two selected readings. -/
theorem Controls.bi (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hη : η ≤ 1/10^14) (hij : i₁ ≠ i₂) :
    let Δ := max |a₀ i₁-a₁ i₁| |a₀ i₂-a₁ i₂|
    |2*x-2*y|/75012032 ≤ Δ ∧ Δ ≤ |2*x-2*y|/9600 := by
  refine ⟨?_,max_le (h.upper hx hy hη _) (h.upper hx hy hη _)⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 75012032),mul_comm _ (75012032:ℝ)]
  exact h.pair hx hy hη hij (le_max_left _ _) (le_max_right _ _)

end Ribbon.Sec

end Newton

end ThreeBody.Space
