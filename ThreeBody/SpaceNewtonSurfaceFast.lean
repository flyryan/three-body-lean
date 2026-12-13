module

public import ThreeBody.SpaceNewtonSurfaceShort

/-! # The fast stream returns exactly the same answers for every input. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

variable {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Ports}
  {σ₀ σ₁ : State} {k₀ : Query}

variable {arr dep : Fin ms.length → ℝ}

theorem quick_eq (g : Panel) : quick g = robust g := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨quick_ok,?_⟩
  simp only [quick,robust,allPairs,Bool.or_eq_true,Bool.and_eq_true]
  exact fun h => h.imp_right (fun h =>
    ⟨⟨Or.inr h.1.1,Or.inr h.1.2⟩,Or.inr h.2⟩)

def fastStep (s : State) (g : Panel) : Option State :=
  if 0 < g.span ∧ quick g = true then
    some ⟨s.time + g.span, s.pending.filter (fun k => !see s.time g k)⟩
  else none

theorem fastStep_eq : fastStep = step := by
  funext s g
  rw [fastStep,quick_eq,step]

def fastAdvance (L : Law) (γ : ℚ) (s : Joint) (g : Panel) : Option Joint := do
  let a ← Scan.step L γ s.1 g
  let b ← fastStep s.2 g
  return (a,b)

theorem fastAdvance_eq (L : Law) (γ : ℚ) : fastAdvance L γ = advance L γ := by
  funext s g
  rw [fastAdvance,fastStep_eq,advance]

def fast (P : Problem) (T γ eQ eV : ℚ) (ms : List Report)
    (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports)
    (gs : List Panel) : Option Box := do
  let s ← gs.foldlM (fastAdvance (laws P) γ) (beginScan P ms cuts ws)
  finishScan P T γ eQ eV ms cuts ws s

theorem fast_eq : fast = combined := by
  funext P T γ eQ eV ms cuts ws gs
  rw [fast,fastAdvance_eq,combined]

theorem fast_physical (H : P₀.Flight h₀ D F)
    (hj : fast P₀ T γ eQ eV ms cuts ws gs = some B₁) :
    Forecast D F B₁ T γ eQ eV ∧ (∃ arr τ dep, Profile F 0 T ms ws arr τ dep) ∧
    (contacts F 0 T).ncard = 2*ms.length ∧ (events F 0 T).ncard = 3*ms.length := by
  rw [fast_eq] at hj
  exact combined_physical H hj

end Surface

end Newton

end ThreeBody.Space
