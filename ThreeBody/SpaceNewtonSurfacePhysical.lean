module

public import ThreeBody.SpaceNewtonSurfaceNumber

/-! # Physical consequences of the two finite tests on identical input. -/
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

theorem accept_ok (H : P₀.Flight h₀ D F)
    (hv : verify P₀ T γ eQ eV gs = some B₁)
    (hc : count (origin P₀) gs ms = true) (hs : splits ms cuts T gs = true)
    (ha : accept ms cuts ws gs = true) :
    ∃ arr τ dep, Profile F 0 T ms ws arr τ dep := by
  obtain ⟨τ,he⟩ := exact_count H hv hc
  have hw := windows H hv he hs
  have h := verified hv
  have hb := cells_of_walk (laws_match _) H (at_origin H) h.ok
  rw [h.time] at hb
  have hr := sweep hb rfl ha
  obtain ⟨arr,dep,ht⟩ := hr.times hw
  exact ⟨arr,τ,dep,profile hw hr.clear ht⟩

theorem physical (H : P₀.Flight h₀ D F)
    (hs : Scan.accept P₀ T γ eQ eV ms cuts gs = some B₁)
    (ha : accept ms cuts ws gs = true) :
    Forecast D F B₁ T γ eQ eV ∧ (∃ arr τ dep, Profile F 0 T ms ws arr τ dep) ∧
    (contacts F 0 T).ncard = 2*ms.length ∧ (events F 0 T).ncard = 3*ms.length := by
  obtain ⟨_,hv,hc,he⟩ := Scan.accept_ok hs
  obtain ⟨arr,τ,dep,h⟩ := accept_ok H hv hc he ha
  exact ⟨Newton.verify_ok H hv,⟨arr,τ,dep,h⟩,h.crossing_count,h.event_count⟩

/-- Run both scans on one stream, so equality of supplied files is unnecessary. -/
abbrev Joint := Scan.State × State

def beginScan (P : Problem) (ms : List Report) (cuts : Fin (ms.length+1) → ℚ)
    (ws : Fin ms.length → Ports) : Joint :=
  (Scan.start P ms cuts, start ms cuts ws)

def advance (L : Law) (γ : ℚ) (s : Joint) (g : Panel) : Option Joint := do
  let a ← Scan.step L γ s.1 g
  let b ← step s.2 g
  return (a,b)

def finishScan (P : Problem) (T γ eQ eV : ℚ) (ms : List Report)
    (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports)
    (s : Joint) : Option Box :=
  if finish ms cuts ws s.2 then Scan.finish P T γ eQ eV ms cuts s.1 else none

def combined (P : Problem) (T γ eQ eV : ℚ) (ms : List Report)
    (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports)
    (gs : List Panel) : Option Box := do
  let s ← gs.foldlM (advance (laws P) γ) (beginScan P ms cuts ws)
  finishScan P T γ eQ eV ms cuts ws s

lemma advance_ok {x y : Joint}
    (hj : gs.foldlM (advance L γ) x = some y) :
    gs.foldlM (Scan.step L γ) x.1 = some y.1 ∧ gs.foldlM step x.2 = some y.2 := by
  induction gs generalizing x with
  | nil =>
    change some x = some y at hj
    cases hj
    exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    rw [List.foldlM_cons] at hj
    obtain ⟨z,hz,ht⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨b,hb,hz⟩ := Option.bind_eq_some_iff.mp he
    cases hz
    rw [List.foldlM_cons,List.foldlM_cons,ha,hb]
    exact ih ht

theorem combined_ok (hj : combined P₀ T γ eQ eV ms cuts ws gs = some B₁) :
    Scan.accept P₀ T γ eQ eV ms cuts gs = some B₁ ∧ accept ms cuts ws gs = true := by
  obtain ⟨z,hz,hf⟩ := Option.bind_eq_some_iff.mp hj
  have h := advance_ok hz
  unfold finishScan at hf
  split at hf
  next he =>
    refine ⟨Option.bind_eq_some_iff.mpr ⟨z.1,h.1,hf⟩,?_⟩
    have hs : gs.foldlM step (start ms cuts ws) = some z.2 := h.2
    simpa only [accept,hs] using he
  contradiction

theorem combined_physical (H : P₀.Flight h₀ D F)
    (hj : combined P₀ T γ eQ eV ms cuts ws gs = some B₁) :
    Forecast D F B₁ T γ eQ eV ∧ (∃ arr τ dep, Profile F 0 T ms ws arr τ dep) ∧
    (contacts F 0 T).ncard = 2*ms.length ∧ (events F 0 T).ncard = 3*ms.length :=
  physical H (combined_ok hj).1 (combined_ok hj).2

end Surface

end Newton

end ThreeBody.Space
