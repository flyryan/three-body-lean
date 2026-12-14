module

public import ThreeBody.SpaceNewtonSecInverse
public import ThreeBody.SpaceNewtonDecodeLimit

/-! # Sharp noiseless erasure and outlier tolerance for the fourteen observations. -/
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

/-- At least n of the real observations are within d of the reported readings.
The subset can depend on the candidate. -/
def Match (n : ℕ) (d : ℝ) (f a : Index → ℝ) : Prop :=
  ∃ s : Finset Index, n ≤ s.card ∧ ∀ i ∈ s, |f i-a i| ≤ d

variable {f₀ : Index → ℝ} {σ₀ : ℝ}

lemma common_two {s t : Finset Index} (hs : 8 ≤ s.card) (ht : 8 ≤ t.card) :
    ∃ i ∈ s ∩ t, ∃ j ∈ s ∩ t, i ≠ j := by
  have h := Finset.card_union_add_card_inter s t
  have hu := (s ∪ t).card_le_univ
  rw [Fintype.card_fin] at hu
  have hi : 1 < (s ∩ t).card := by omega
  exact Finset.one_lt_card.mp hi

/-- Diameter of the possible launch multipliers under adversarial errors. -/
theorem Controls.six (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hη : η ≤ 1/10^14)
    (h₀ : Match 8 ρ f₀ a₀) (h₁ : Match 8 σ₀ f₀ a₁) :
    |2*x-2*y| ≤ 75012032*(ρ+σ₀) := by
  obtain ⟨s,hs,ha⟩ := h₀
  obtain ⟨t,ht,hb⟩ := h₁
  obtain ⟨i,hi,j,hj,hij⟩ := common_two hs ht
  have h₂ (k : Index) (hk : k ∈ s ∩ t) : |a₀ k - a₁ k| ≤ ρ+σ₀ := by
    obtain ⟨hk',hk''⟩ := Finset.mem_inter.mp hk
    exact (abs_sub_le _ (f₀ k) _).trans
      (add_le_add ((abs_sub_comm _ _).le.trans (ha _ hk')) (hb _ hk''))
  exact h.pair hx hy hη hij (h₂ i hi) (h₂ j hj)

theorem Controls.unique_six (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hη : η ≤ 1/10^14)
    (h₀ : Match 8 0 f₀ a₀) (h₁ : Match 8 0 f₀ a₁) : x = y := by
  have he := h.six hx hy hη h₀ h₁
  rw [add_zero,mul_zero,abs_nonpos_iff] at he
  linarith only [he]

/-- Seven corruptions can hide any two launches, even with no rounding. -/
theorem seven_hide (a₀ a₁ : Index → ℝ) :
    ∃ f, Match 7 0 f a₀ ∧ Match 7 0 f a₁ := by
  let s : Finset Index := Finset.univ.filter fun i => i.val < 7
  let t : Finset Index := Finset.univ.filter fun i => ¬i.val < 7
  refine ⟨fun i => if i.val < 7 then a₀ i else a₁ i,
    ⟨s,by unfold s; decide +kernel,?_⟩,⟨t,by unfold t; decide +kernel,?_⟩⟩
  · intro i hi
    simp [(Finset.mem_filter.mp hi).2]
  intro i hi
  simp [(Finset.mem_filter.mp hi).2]

end Ribbon.Sec

end Newton

end ThreeBody.Space
