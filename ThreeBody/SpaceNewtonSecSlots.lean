module

public import ThreeBody.SpaceNewtonSecFlights

/-! # Transfer from panel numerators to the fourteen true readings. -/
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

/-- Both signs of a parameter difference are retained. -/
def Controls (η : ℚ) (x y : ℝ) (a₀ a₁ : Index → ℝ) : Prop :=
  ∀ i : Index, |(a₀ i - (pickOutput i).center x) - (a₁ i - (pickOutput i).center y)| ≤
    (η:ℝ) * |x-y|

def Calibrated (R : ℕ) (ts : List Target) (h : ts.length = 7) : Prop :=
  ∀ (i : Index) (x : ℝ), (if i.val%2 = 0 then timeValue R (selected ts h i).time x
    else timeValue R (selected ts h i).dist x) = (pickOutput i).center x

def readings (ts : List Target) (h : ts.length = 7) (F : ℝ → Triple3)
    (τ : Fin ts.length → ℝ) (i : Index) : ℝ :=
  output i (selected ts h i).label F (τ ((row i).cast h.symm))

lemma Calibrated.controls (h₀ : Calibrated R ts h₇)
    (h₁ : ∀ j, Duo R (ts.get j) η F G x y (τ j) (σ j)) :
    Controls η x y (readings ts h₇ F τ) (readings ts h₇ G σ) := by
  intro i
  rw [←h₀ i x,←h₀ i y]
  have hz := h₁ ((row i).cast h₇.symm)
  unfold readings output
  split
  · exact hz.time
  exact hz.dist

include hl hn hx hy in
theorem slots (H : MaximalFlight M Q V D F) (J : MaximalFlight M Q' V' D' G)
    (h : Shared C.size b₁ x y Q V Q' V')
    (ha : accepts C b₁ ts T ws = true) (he : extra C η 0 b₁ ts ws = true)
    (h₀ : Calibrated C.size ts h₇)
    (ht : Listing C.size F x 0 T ts τ) (hs : Listing C.size G y 0 T ts σ) :
    Controls η x y (readings ts h₇ F τ) (readings ts h₇ G σ) :=
  h₀.controls (flights hl hn hx hy H J h ha he ht hs)

end Ribbon.Sec

end Newton

end ThreeBody.Space
