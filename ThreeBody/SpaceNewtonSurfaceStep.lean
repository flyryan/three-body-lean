module

public import ThreeBody.SpaceNewtonSurfaceHorner
public import ThreeBody.SpaceNewtonScanStep

/-! # Finite tests for transverse threshold contacts and rational time brackets. -/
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

structure Query where
  time : ℚ
  kind : Option (Pair × Bool)
  deriving Inhabited

def questions (p : Pair) (w : Ports) : List Query :=
  [⟨w.a,some (p,false)⟩, ⟨w.b,some (p,true)⟩, ⟨w.c,some (p,true)⟩, ⟨w.d,some (p,false)⟩]

def prompts (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports) :=
  List.ofFn (fun i => (⟨cuts i, none⟩ : Query)) ++
    (List.finRange ms.length).flatMap (fun i => questions (ms.get i).label (ws i))

def Ordered (l r : ℚ) (m : Report) (w : Ports) : Prop :=
  l ≤ w.a ∧ w.a < w.b ∧ w.b ≤ m.left ∧ m.right ≤ w.c ∧ w.c < w.d ∧ w.d ≤ r

instance (l r : ℚ) (m : Report) (w : Ports) : Decidable (Ordered l r m w) := by
  unfold Ordered
  infer_instance

def arranged (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports) :=
  (List.finRange ms.length).all (fun i =>
    decide (Ordered (cuts i.castSucc) (cuts i.succ) (ms.get i) (ws i)))

structure State where
  time : ℚ
  pending : List Query

def start (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports) : State :=
  ⟨0, prompts ms cuts ws⟩

def see (t : ℚ) (g : Panel) (k : Query) :=
  decide (t ≤ k.time ∧ k.time ≤ t + g.span) &&
  match k.kind with
  | none => decide (3/5 < g.gap)
  | some (p,flag) => test (track g p) ((k.time-t)/g.span) flag

def robust (g : Panel) :=
  decide (3/5 < g.gap) || allPairs (fun p => transverse (track g p))

def step (s : State) (g : Panel) : Option State :=
  if 0 < g.span ∧ robust g = true then
    some ⟨s.time + g.span, s.pending.filter (fun k => !see s.time g k)⟩
  else none

def finish (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports)
    (s : State) : Bool :=
  s.pending.isEmpty && arranged ms cuts ws

def accept (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) (ws : Fin ms.length → Ports)
    (gs : List Panel) : Bool :=
  match gs.foldlM step (start ms cuts ws) with
  | none => false
  | some z => finish ms cuts ws z

lemma arranged_ok {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Ports}
    (ho : arranged ms cuts ws = true) (i : Fin ms.length) :
    Ordered (cuts i.castSucc) (cuts i.succ) (ms.get i) (ws i) :=
  of_decide_eq_true (List.all_eq_true.mp ho i (List.mem_finRange i))

end Surface

end Newton

end ThreeBody.Space
