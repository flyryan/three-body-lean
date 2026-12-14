module

public import ThreeBody.SpaceNewtonRibbonCombine

/-! # Streaming rational verification of the entire real-parameter family -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}

/-- This state contains one boundary, and predictions left to check in order. -/
structure State where
  base : Anchor
  todo : List Target

structure Piece where
  panel : Sheet
  event : Bool

def consume (C : Setup) (b : Anchor) (w : Piece) (r : Bill) (ts : List Target) :
    Option (List Target) :=
  if w.event then
    match ts with
    | [] => none
    | p::ps => if confirmed C b w.panel r p then some ps else none
  else if quiet C w.panel r then some ts else none

def step (C : Setup) (s : State) (w : Piece) : Option State := do
  let r ← purchase C s.base w.panel
  let ts ← consume C s.base w r s.todo
  return ⟨s.base.after w.panel r.dq r.dv,ts⟩

def atClock (R : ℕ) (b : Anchor) (T : ℚ) : Bool :=
  cost (minus (times T.den b.clock) [T.num * (R:ℤ)]) == 0

def doneAt (C : Setup) (T : ℚ) (s : State) : Bool :=
  s.todo.isEmpty && atClock C.size s.base T

def accepts (C : Setup) (b : Anchor) (ts : List Target) (T : ℚ) (ws : List Piece) : Bool :=
  (decide (0 < C.size ∧ 0 < C.away ∧ 0 < T) && atClock C.size b 0) &&
  match ws.foldlM (step C) ⟨b,ts⟩ with
  | none => false
  | some s => doneAt C T s

variable {s₀ s₁ : State} {w₀ : Piece} {ws : List Piece} {T : ℚ}

lemma atClock_ok (hr : 0 < R) (hh : atClock R b₁ T = true) (hx : |x| ≤ 1) :
    b₁.time R x = T := by
  have hh' := beq_iff_eq.mp hh
  have he := val_zero _ hx hh'
  rw [minus_ev,times_ev,ev,ev, mul_zero,add_zero,Int.cast_natCast,Int.cast_mul,Int.cast_natCast] at he
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hd : 0 < (T.den:ℝ) := by exact_mod_cast T.den_pos
  rw [Anchor.time,timeValue,Rat.cast_def,div_eq_div_iff hr'.ne' hd.ne']
  linarith only [he]

variable (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
  (H : Dynamics M F) (hx : |x| ≤ 1)

include hl hn H hx

theorem step_ok (hb : At C.size s₀.base x F) (hs : step C s₀ w₀ = some s₁) :
    At C.size s₁.base x F ∧ ∀ z, Sweep C F x (s₁.base.time C.size x) z s₁.todo →
      Sweep C F x (s₀.base.time C.size x) z s₀.todo := by
  obtain ⟨r,ha,ht⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨rest,hb',ht'⟩ := Option.bind_eq_some_iff.mp ht
  cases Option.some.inj ht'
  have hh := purchase_ok ha
  refine ⟨hh.next hl hn H hx hb,fun z hz => ?_⟩
  unfold consume at hb'
  split at hb'
  · split at hb'
    · contradiction
    · rename_i p ps hps
      split at hb'
      · rename_i hg
        cases Option.some.inj hb'
        rw [hps]
        exact hh.hit hl hn H hx hb hz hg
      contradiction
  · split at hb'
    · rename_i hg
      cases Option.some.inj hb'
      exact hh.skip hl hn H hx hb hz hg
    contradiction

theorem scan_ok (hb : At C.size s₀.base x F)
    (hs : ws.foldlM (step C) s₀ = some s₁) (hf : s₁.todo = []) :
    Sweep C F x (s₀.base.time C.size x) (s₁.base.time C.size x) s₀.todo := by
  induction ws generalizing s₀ with
  | nil =>
    cases Option.some.inj hs
    rw [hf]
    exact Sweep.empty
  | cons w ws ih =>
    rw [List.foldlM_cons] at hs
    obtain ⟨mid,hstep,ht⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨ha,hc⟩ := step_ok hl hn H hx hb hstep
    exact hc _ (ih ha ht)

theorem accepts_ok (hb : At C.size b₁ x F) (hs : accepts C b₁ ts T ws = true) :
    0 < (C.away:ℝ) ∧ 0 < (T:ℝ) ∧ Sweep C F x 0 T ts := by
  unfold accepts at hs
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hd,hb₀⟩ := Bool.and_eq_true_iff.mp hu
  obtain ⟨hr,hc,ht⟩ := of_decide_eq_true hd
  refine ⟨by exact_mod_cast hc,by exact_mod_cast ht,?_⟩
  split at hv
  · contradiction
  rename_i u he
  obtain ⟨ht',hu'⟩ := Bool.and_eq_true_iff.mp hv
  have hg := scan_ok hl hn H hx (s₀:=⟨b₁,ts⟩) hb he (List.isEmpty_iff.mp ht')
  change Sweep C F x (b₁.time C.size x) (u.base.time C.size x) ts at hg
  rwa [atClock_ok hr hb₀ hx,Rat.cast_zero,atClock_ok hr hu' hx] at hg

end Ribbon

end Newton

end ThreeBody.Space
