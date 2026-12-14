module

public import ThreeBody.SpaceNewtonSecRefineTable

/-! # Two known slots or an unknown set of at least eight good slots. -/
@[expose] public section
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

open Recover

namespace Refine
variable {N b₀' : ℕ} {f₀ f' : Index → ℚ} {a₀ a₁ : Index → ℝ}
  {i₁ i₂ : Index} {p₁ q₁ : ℚ} {η₀ δ₀ : ℝ}
  {τ₀ d₀ : Fin 7 → ℝ} {s₀ : Finset Index}

inductive Mode where
  | pair (i j : Index)
  | six

def Mode.supports : Mode → Finset Index → Prop
  | .pair i j, s => i ≠ j ∧ i ∈ s ∧ j ∈ s
  | .six, s => 8 ≤ s.card

def Mode.result : Mode → ℕ → (Index → ℚ) → ℚ
  | .pair i j, n, f => twoN n f i j
  | .six, n, f => robust n f

variable {mode : Mode}

/-- This generic lemma keeps all the ranks valid for arbitrary bisection order
and arbitrary values in the corrupted slots. -/
theorem selected_ok (h : mode.supports s₀) (hx : |x| ≤ 1) (hd : 0 ≤ d)
    (hh : ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → |(twoN N f₀ i j:ℝ) - 2*x| ≤ d) :
    |(mode.result N f₀:ℝ) - 2*x| ≤ d := by
  cases mode with
  | pair i j => exact hh i h.2.1 j h.2.2 h.1
  | six =>
    have hs : 8 ≤ s₀.card := h
    have hu : 2*x - d ≤ 2 := by linarith only [(abs_le.mp hx).2,hd]
    have row_ok (i : Index) (hi : i ∈ s₀) :
        |(select (twoN N f₀ i):ℝ) - 2*x| ≤ d := by
      rw [select_eq,abs_le]
      constructor
      · suffices he : 2*x - d ≤ (seventh (twoN N f₀ i):ℝ) by linarith only [he]
        refine lower_seventh hu hs ?_
        intro j hj
        by_cases hij : i = j
        · subst j; simpa [twoN] using hu
        linarith only [(abs_le.mp (hh i hi j hj hij)).1]
      rw [sub_le_iff_le_add]
      have hc : 7 ≤ (s₀.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
      refine upper_seventh hc ?_
      intro j hj
      obtain ⟨hij,hj'⟩ := Finset.mem_erase.mp hj
      exact sub_le_iff_le_add.mp (abs_le.mp (hh i hi j hj' hij.symm)).2
    rw [Mode.result,robust,select_eq,abs_le]
    constructor
    · have he := lower_seventh (f:=fun i => select (twoN N f₀ i)) hu hs (by
        intro j hj
        linarith only [(abs_le.mp (row_ok j hj)).1])
      linarith only [he]
    rw [sub_le_iff_le_add]
    exact upper_seventh (le_trans (by decide : 7 ≤ 8) hs) fun j hj =>
      sub_le_iff_le_add.mp (abs_le.mp (row_ok j hj)).2

lemma initial (h : mode.supports s₀) (hx : |x| ≤ 1) (hρ : 0 ≤ ρ)
    (he : Seven.Within x τ₀ d₀)
    (hf : ∀ i ∈ s₀, |(f₀ i:ℝ)-Recover.reading τ₀ d₀ i| ≤ ρ) :
    |(mode.result 72 f₀:ℝ)-2*x| ≤ 7/10^19+75012000*ρ :=
  selected_ok h hx (by positivity) fun i hi j hj hij => two_ok hij hx he (hf i hi) (hf j hj)

lemma result_bound (h : mode.supports s₀) (hx : |x| ≤ 1) (hd : 0 ≤ d)
    (hf : ∀ i ∈ s₀, |(f₀ i:ℝ)-centers x i| ≤ d) (N : ℕ) :
    |(mode.result N f₀:ℝ)-2*x| ≤ 2/2^N+75012000*d :=
  selected_ok h hx (by positivity) fun i hi j hj hij => estimate _ hij hx (hf i hi) (hf j hj)

end Refine

end Ribbon.Sec

end Newton

end ThreeBody.Space
