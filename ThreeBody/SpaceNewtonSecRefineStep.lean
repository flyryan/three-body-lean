module

public import ThreeBody.SpaceNewtonSecRefineBias

/-! # One new evaluation gains twenty-one inverse bits, up to the measuring error. -/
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

variable {mode : Mode}

/-- Absolute tolerance of the next forward call. -/
def precision (b : ℕ) := b+51

/-- Depth of the rational bisection on the corrected polynomials. -/
def depth (b : ℕ) := b+25

noncomputable def bit (b : ℕ) : ℝ := 1 / 2^b
noncomputable def radius (b : ℕ) (ρ : ℝ) := bit b + 75012032 * ρ

lemma bit_pos (b : ℕ) : 0 < bit b := by unfold bit; positivity

lemma step_price (b : ℕ) (hρ : 0 ≤ ρ) :
    2/2^depth b + 75012000*(ρ+bit (precision b)+(1/10^14)*(radius b ρ/2)) ≤
      radius (b+21) ρ := by
  unfold radius precision depth bit
  simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
  have hu : 0 ≤ ((2:ℝ)^b)⁻¹ := by positivity
  norm_num
  linarith only [hu,hρ]

def next (mode : Mode) (b : ℕ) (p : ℚ) (f ref : Index → ℚ) : ℚ :=
  let v := Vector.ofFn (adjust p f ref)
  mode.result (depth b) (fun i => v[i.val])

lemma next_eq (mode : Mode) (b : ℕ) (p : ℚ) (f ref : Index → ℚ) :
    next mode b p f ref = mode.result (depth b) (adjust p f ref) := by
  unfold next
  dsimp only
  congr 1
  funext i
  exact Vector.getElem_ofFn i.isLt

/-- Same launch law, fixed mass and offsets, and one forward call
enclosing the readings at the current estimate, on the good slots. -/
theorem next_ok (h : mode.supports s₀) (hx : |x| ≤ 1) (hρ : 0 ≤ ρ)
    (hr : ∀ i ∈ s₀, |(f₀ i:ℝ)-a₀ i| ≤ ρ)
    (hp : |(p₁:ℝ)-2*x| ≤ radius b ρ)
    (he : Controls (1/10^14) x (half p₁) a₀ a₁)
    (ht : ∀ i ∈ s₀, |(f' i:ℝ)-a₁ i| ≤ bit (precision b)) :
    |(next mode b p₁ f₀ f':ℝ)-2*x| ≤ radius (b+21) ρ := by
  rw [next_eq]
  have hu : 0 ≤ ρ+bit (precision b)+(1/10^14)*(radius b ρ/2) := by
    unfold radius bit
    positivity
  exact (result_bound h hx hu (fun i hi => adjust_ok hx hp he (hr i hi) (ht i hi)) _).trans
    (step_price b hρ)

end Refine

end Ribbon.Sec

end Newton

end ThreeBody.Space
