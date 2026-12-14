module

public import ThreeBody.SpaceNewtonSecRefineStep

/-! # Finite adaptive correction with local accuracy obligations only. -/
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

variable {mode : Mode} {eval₀ : ℚ → ℕ → Index → ℚ}

def bits (b n : ℕ) := b+21*n

/-- Each call uses the clipped physical multiplier and a requested precision.
A table can serve as the callback, provided it matches the actual queries. -/
def run (mode : Mode) (f : Index → ℚ) (eval₀ : ℚ → ℕ → Index → ℚ)
    (b : ℕ) (seed : ℚ) : ℕ → ℚ
  | 0 => seed
  | n+1 =>
    let p := run mode f eval₀ b seed n
    next mode (bits b n) p f (eval₀ (clip p) (precision (bits b n)))

def Honest (s : Finset Index) (x : ℝ) (a : Index → ℝ) (b : ℕ) (p : ℚ)
    (eval₀ : ℚ → ℕ → Index → ℚ) : Prop :=
  ∃ ref : Index → ℝ, Controls (1/10^14) x (half p) a ref ∧
    ∀ i ∈ s, |(eval₀ (clip p) (precision b) i:ℝ)-ref i| ≤ bit (precision b)

lemma bits_succ (b n : ℕ) : bits b (n+1) = bits b n + 21 := by unfold bits; omega

theorem run_ok (h : mode.supports s₀) (hx : |x| ≤ 1) (hρ : 0 ≤ ρ)
    (hr : ∀ i ∈ s₀, |(f₀ i:ℝ)-a₀ i| ≤ ρ)
    (hp : |(p₁:ℝ)-2*x| ≤ radius b ρ)
    (hc : ∀ n < N, Honest s₀ x a₀ (bits b n) (run mode f₀ eval₀ b p₁ n) eval₀) :
    |(run mode f₀ eval₀ b p₁ N:ℝ)-2*x| ≤ radius (bits b N) ρ := by
  induction N with
  | zero => simpa [bits,run] using hp
  | succ n ih =>
    have hu := ih (fun k hk => hc k (by omega))
    obtain ⟨a,he,ht⟩ := hc n (by omega)
    rw [run,bits_succ]
    exact next_ok h hx hρ hr hu he ht

def refine (mode : Mode) (f : Index → ℚ) (eval₀ : ℚ → ℕ → Index → ℚ) (n : ℕ) :=
  run mode f eval₀ 60 (mode.result 72 f) n

/-- The polynomial table supplies sixty initial bits before the first solver call.
Subsequent estimates have no additive floor from the fit. -/
theorem refine_ok (h : mode.supports s₀) (hx : |x| ≤ 1) (hρ : 0 ≤ ρ)
    (he : Seven.Within x τ₀ d₀)
    (hr : ∀ i ∈ s₀, |(f₀ i:ℝ) - Recover.reading τ₀ d₀ i| ≤ ρ)
    (hc : ∀ n < N, Honest s₀ x (Recover.reading τ₀ d₀) (bits 60 n)
      (refine mode f₀ eval₀ n) eval₀) :
    |(refine mode f₀ eval₀ N:ℝ)-2*x| ≤ 1/2^(60+21*N)+75012032*ρ := by
  have hh := initial h hx hρ he hr
  have hp : |(mode.result 72 f₀:ℝ)-2*x| ≤ radius 60 ρ := by
    unfold radius bit
    linarith only [hh,hρ]
  exact run_ok h hx hρ hr hp hc

end Refine

end Ribbon.Sec

end Newton

end ThreeBody.Space
