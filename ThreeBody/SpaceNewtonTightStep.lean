module

public import ThreeBody.SpaceNewtonTightTube
public import ThreeBody.SpaceNewtonSurfaceFast

/-! # One-pass trajectory and threshold validator with arbitrary permitted uncertainty. -/
@[expose] public section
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

structure State where
  box : Box
  pending : List Report
  sweep : Surface.State

def start (b : Box) (ms : List Report) (cuts : Fin (ms.length+1) → ℚ)
    (ws : Fin ms.length → Surface.Ports) : State :=
  ⟨b,ms,Surface.start ms cuts ws⟩

def step (L : Law) (δ γ : ℚ) (s : State) (g : Panel) : Option State :=
  if γ ≤ g.gap ∧ check L δ s.box g = true then do
    let ns ← Scan.consume s.box g s.pending
    let z ← Surface.fastStep s.sweep g
    return ⟨g.after s.box,ns,z⟩
  else none

def finish (b : Box) (T γ eQ eV : ℚ) (ms : List Report) (cuts : Fin (ms.length+1) → ℚ)
    (ws : Fin ms.length → Surface.Ports) (s : State) : Option Box :=
  if b.time = 0 ∧ 0 < γ ∧ 0 < T ∧ s.pending = [] ∧ cuts 0 = 0 ∧ cuts (Fin.last ms.length) = T ∧
      Surface.finish ms cuts ws s.sweep = true ∧
      s.box.time = T ∧ s.box.eq < eQ ∧ s.box.ev < eV then some s.box else none

/-- δ bounds each change in G*mᵢ. The two radii of b already account for
initial position and velocity uncertainty, in the maximum of body norms. -/
def accept (L : Law) (δ : ℚ) (b : Box) (T γ eQ eV : ℚ)
    (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Surface.Ports)
    (gs : List Panel) : Option Box := do
  let s ← gs.foldlM (step L δ γ) (start b ms cuts ws)
  finish b T γ eQ eV ms cuts ws s

variable {s₀ s₁ : State}

theorem step_ok (hs : step L δ γ s₀ g = some s₁) :
    γ ≤ g.gap ∧ Valid L δ s₀.box g ∧ s₁.box = g.after s₀.box ∧
    Scan.consume s₀.box g s₀.pending = some s₁.pending ∧
    Surface.step s₀.sweep g = some s₁.sweep := by
  unfold step at hs
  split at hs
  next hh =>
    obtain ⟨k,hk,hz⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨z,hz',he⟩ := Option.bind_eq_some_iff.mp hz
    rw [Surface.fastStep_eq] at hz'
    cases he
    exact ⟨hh.1,check_ok hh.2,rfl,hk,hz'⟩
  contradiction

end Tight

end Newton

end ThreeBody.Space
