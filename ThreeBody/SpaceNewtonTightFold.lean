module

public import ThreeBody.SpaceNewtonTightMarks

/-! # The streaming test carries all accepted errors through every prefix. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

open Local
variable {M₀ : Masses} {L : Law} {g : Panel} {δ ε γ eQ eV T : ℚ}
  {gs : List Panel} {ms : List Report} {B₀ B₁ : Box} {R : ℕ}
  {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Surface.Ports}

variable {a b c l r : ℝ}

variable (hg : Valid L δ B₀ g) (hl : L.Matches M₀) (hn : Nearby L δ M)

variable (H : MaximalFlight M Q V D F) {s₀ s₁ : State}

structure Progress (F : ℝ → Triple3) (D : Set ℝ) (γ : ℚ) (s₀ s₁ : State) (gs : List Panel) : Prop where
  last : At s₁.box D F
  safe : (s₀.box.time:ℝ) ≠ s₁.box.time →
    ∀ x ∈ uIcc (s₀.box.time:ℝ) (s₁.box.time:ℝ), x ∈ D ∧ Apart (F x) γ
  cells : Surface.Cells F s₀.box gs s₁.box.time
  census : Census F s₀.box.time s₁.box.time s₀.pending
  sweep : gs.foldlM Surface.step s₀.sweep = some s₁.sweep

include hl hn H
theorem progress (ha : At s₀.box D F) (hs : gs.foldlM (step L δ γ) s₀ = some s₁)
    (he : s₁.pending = []) : Progress F D γ s₀ s₁ gs := by
  induction gs generalizing s₀ with
  | nil =>
    change some s₀ = some s₁ at hs
    cases hs
    refine ⟨ha,fun h => (h rfl).elim,?_,?_,rfl⟩
    · rw [Surface.Cells]
    rw [he]
    exact Census.empty
  | cons g gs ih =>
    rw [List.foldlM_cons] at hs
    obtain ⟨v,hg,hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hmin,hc,hv,hm,hz⟩ := step_ok hg
    have hr := ih (s₀ := v) (by rw [hv]; exact hc.next hl hn H ha) hw
    have ht := hc.slice hl hn H ha
    refine ⟨hr.last,?_,?_,?_,?_⟩
    · intro _ x hx
      apply onward _ hr.safe hx
      rw [hv]
      intro y hy
      obtain ⟨u,hu,rfl⟩ := on_span hy
      have hf := hc.here hl hn H ha hu
      exact ⟨hf.1,hf.2.1.weaken (by exact_mod_cast hmin)⟩
    · rw [Surface.Cells]
      exact ⟨ht,hv ▸ hr.cells⟩
    · exact prepend ht hc.span hm (by rw [←hv];exact hr.census)
    rw [List.foldlM_cons,hz]
    exact hr.sweep

end Tight

end Newton

end ThreeBody.Space
