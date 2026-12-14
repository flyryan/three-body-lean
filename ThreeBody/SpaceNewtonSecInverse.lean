module

public import ThreeBody.SpaceNewtonSecDirection

/-! # No additive resolution limit in the inverse estimate. -/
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

theorem Controls.swap (h : Controls η x y a₀ a₁) : Controls η y x a₁ a₀ := by
  intro i
  rw [abs_sub_comm,abs_sub_comm y]
  exact h i

lemma Controls.ordered_pair (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxy : x ≤ y) (hij : i₁ ≠ i₂) (hi : |a₀ i₁-a₁ i₁| ≤ d) (hj : |a₀ i₂-a₁ i₂| ≤ d) :
    (y-x) ≤ 37506000*(d+(η:ℝ)*(y-x)) := by
  have hp : 0 < (gain (combo i₁ i₂):ℝ) := by exact_mod_cast (all_pairs i₁ i₂ hij).1
  have hh := (abs_le.mp (h.orient_error i₁ i₂)).1
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
  have hw := Recover.secant (combo i₁ i₂) hx hy hxy
  have hv := (abs_le.mp (oriented_diff i₁ i₂ a₀ a₁ d hi hj)).1
  have hd := (abs_nonneg _).trans hi
  have he := (abs_nonneg _).trans (h i₁)
  rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy)] at he
  have ha := mul_le_mul_of_nonneg_right (weight_ok hij) (add_nonneg hd he)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hh,hw,hv,ha]

lemma Controls.prior (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hij : i₁ ≠ i₂) (hi : |a₀ i₁-a₁ i₁| ≤ d) (hj : |a₀ i₂-a₁ i₂| ≤ d) :
    |x-y| ≤ 37506000*(d+(η:ℝ)*|x-y|) := by
  rcases le_total x y with hxy|hxy
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.ordered_pair hx hy hxy hij hi hj
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact h.swap.ordered_pair hy hx hxy hij ((abs_sub_comm _ _).le.trans hi)
    ((abs_sub_comm _ _).le.trans hj)

/-- A Lipschitz inverse in physical units for all 91 pair choices. -/
theorem Controls.pair (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hη : η ≤ 1/10^14) (hij : i₁ ≠ i₂)
    (hi : |a₀ i₁-a₁ i₁| ≤ d) (hj : |a₀ i₂-a₁ i₂| ≤ d) :
    |2*x-2*y| ≤ 75012032*d := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr hη
  push_cast at hh
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h.prior hx hy hij hi hj,mul_le_mul_of_nonneg_right hh (abs_nonneg (x-y)),
    (abs_nonneg _).trans hi]

theorem Controls.injective (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hη : η ≤ 1/10^14) (hij : i₁ ≠ i₂)
    (hi : a₀ i₁ = a₁ i₁) (hj : a₀ i₂ = a₁ i₂) : x = y := by
  have hh := h.pair (d:=0) hx hy hη hij (by simp [hi]) (by simp [hj])
  rw [mul_zero,abs_nonpos_iff] at hh
  linarith only [hh]

end Ribbon.Sec

end Newton

end ThreeBody.Space
