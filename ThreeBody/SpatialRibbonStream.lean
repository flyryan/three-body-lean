module

public import ThreeBody.SpatialRibbonComponents

/-! # The one-pass program is the full mathematical test -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- One boundary, the remaining entries and one small summary per sheet.
There is no need to retain the preceding position polynomials. -/
abbrev Progress := State × List Band

def beginState (m : ℕ) (r : ℚ) : Progress := (⟨seed m r,targets m⟩,[])

def nextState (m : ℕ) (r : ℚ) (s : Progress) (w : Piece) : Option Progress := do
  let v ← step (settings m r) s.1 w
  return (v,band (units m) w :: s.2)

def finish (m : ℕ) (r : ℚ) (s : Progress) :=
  doneAt (settings m r) 12 s.1 &&
    divides (units m) (seed m r).clock (targets m) 12 s.2.reverse sevenCuts

def stream (m : ℕ) (r : ℚ) (ws : List Piece) :=
  match ws.foldlM (nextState m r) (beginState m r) with
  | none => false
  | some s => finish m r s

lemma progress (m : ℕ) (r : ℚ) (ws : List Piece) (s : State) (bs : List Band) :
    ws.foldlM (nextState m r) (s,bs) =
    (ws.foldlM (step (settings m r)) s).map
      (fun z => (z,(ws.map (band (units m))).reverse ++ bs)) := by
  induction ws generalizing s bs with
  | nil => rfl
  | cons w ws ih =>
    cases he : step (settings m r) s w <;>
      simp [List.foldlM_cons,nextState,he,Option.bind_eq_bind]
    exact ih _ _

theorem streaming (hm : 0 < m) (r : ℚ) (ws : List Piece) :
    stream m r ws = verify m r ws := by
  have hb : atClock (settings m r).size (seed m r) 0 = true := by
    simp [atClock,seed,Local.minus,Local.times,Local.plus]
    rfl
  have hu : 0 < (settings m r).size ∧ 0 < (settings m r).away ∧ (0:ℚ) < 12 :=
    ⟨units_pos hm,by norm_num [settings]⟩
  rw [stream,beginState,progress,verify,check,accepts,decide_eq_true hu,hb]
  cases ws.foldlM (step (settings m r)) ⟨seed m r,targets m⟩ <;>
    simp [finish,divided]

end ThreeBody.Space.Newton.Ribbon.SevenRun
