module

public import ThreeBody.SpaceNewtonTransportLocal

/-! # Streaming acceptance with one shared response table per Taylor interval. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}
variable {ms : List Report} {cuts : Fin (ms.length+1) → ℚ}
  {ws : Fin ms.length → Surface.Ports} {bs : List Bundle}

structure State where
  track : Tight.State
  count : ℕ
  gram : Square

variable {s₀ s₁ : State}

def beginState (S : ℕ) (δ : ℚ) (z : Box) (ms : List Report) (cuts : Fin (ms.length+1) → ℚ)
    (ws : Fin ms.length → Surface.Ports) : State :=
  ⟨Tight.start z ms cuts ws,0,first S z δ⟩

def State.localBox (s : State) (K S : ℕ) : Box :=
  refit K S s.count s.gram s.track.box

def State.tighter (s : State) (K S : ℕ) : Tight.State :=
  { s.track with box := s.localBox K S }

@[noinline] def install (K S : ℕ) (s : State) (z : Tight.State) (b : Bundle) (A : Square)
    (a : Tight.Price) : State :=
  let r := bounds (posCost b.g.scale a) (velCost b.g a) 0
  ⟨z,s.count+1,advance K S A s.gram (divisor b.g) r⟩

/-- The second-order check uses the full force bound to enclose the path
inside the panel. The signed matrix estimate controls the next input. -/
@[noinline] def step (K S : ℕ) (L : Law) (δ γ : ℚ) (s : State) (b : Bundle) :
    Option State := do
  let z ← Tight.step L δ γ (s.tighter K S) b.g
  let A := matrix b
  let a := proposal L δ b (s.localBox K S)
  if Starts b ∧ Ends b A ∧ Legal a then some (install K S s z b A a) else none

def accept (K S : ℕ) (L : Law) (δ : ℚ) (z : Box) (T γ eQ eV : ℚ)
    (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Surface.Ports)
    (bs : List Bundle) : Option Box :=
  if 0 < K ∧ 0 < S then do
    let s ← bs.foldlM (step K S L δ γ) (beginState S δ z ms cuts ws)
    Tight.finish z T γ eQ eV ms cuts ws s.track
  else none

lemma step_ok (hs : step K S L δ γ s₀ b = some s₁) :
    Tight.step L δ γ (s₀.tighter K S) b.g = some s₁.track ∧
    Starts b ∧ Ends b (matrix b) ∧ Legal (proposal L δ b (s₀.localBox K S)) ∧
    s₁.count = s₀.count + 1 ∧
    s₁.gram = (install K S s₀ s₁.track b (matrix b) (proposal L δ b (s₀.localBox K S))).gram := by
  obtain ⟨v,hv,hh⟩ := Option.bind_eq_some_iff.mp hs
  dsimp only at hh
  split at hh
  next h =>
    cases hh
    exact ⟨hv,h.1,h.2.1,h.2.2,rfl,rfl⟩
  contradiction

end Transport

end Newton

end ThreeBody.Space
