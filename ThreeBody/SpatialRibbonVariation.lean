module

public import ThreeBody.SpatialRibbonStream
public import ThreeBody.SpaceNewtonSecTest

/-! # Streaming the checks on changes in the prediction error -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- State of the second pass over the integer data. -/
structure Variation where
  index : ℕ
  start : Anchor
  remaining : List Target

def firstVariation (m : ℕ) (r : ℚ) : Variation := ⟨0,seed m r,targets m⟩

def charge (m : ℕ) (r η : ℚ) (s : Variation) (w : Piece) :=
  Sec.issue (settings m r) η s.index s.start s.remaining w

def advance (s : Variation) (w : Piece) (bill : Bill) : Variation :=
  ⟨s.index+1,s.start.after w.panel bill.dq bill.dv,
    if w.event then s.remaining.tail else s.remaining⟩

def vary (m : ℕ) (r η : ℚ) (s : Variation) (w : Piece) :=
  (charge m r η s w).map (advance s w)

def accepted (s : Option Variation) :=
  match s with
  | none => false
  | some v => v.remaining.isEmpty

theorem variation_steps (m : ℕ) (r η : ℚ) (ws : List Piece) (s : Variation) :
    accepted (ws.foldlM (vary m r η) s) =
      Sec.extra (settings m r) η s.index s.start s.remaining ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldlM_cons,Sec.extra]
    cases hh : Sec.issue (settings m r) η s.index s.start s.remaining w with
    | none => simp [vary,charge,hh,accepted]
    | some b =>
      simp only [vary,charge,hh,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      exact ih (advance s w b)

def varied (m : ℕ) (r η : ℚ) (ws : List Piece) :=
  accepted (ws.foldlM (vary m r η) (firstVariation m r))

lemma extra_spec (m : ℕ) (r η : ℚ) (ws : List Piece) :
    varied m r η ws = Sec.extra (settings m r) η 0 (seed m r) (targets m) ws :=
  variation_steps m r η ws _

end ThreeBody.Space.Newton.Ribbon.SevenRun
