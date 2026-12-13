module

public import ThreeBody.SpaceArithCircuitProjection
public import ThreeBody.SpaceArithCircuitTable

/-! # A single scalar precision suffices throughout each shared table -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

lemma map_sweep (H : Morphism A B f) (P : Params α) (v : Coord → α) (n : ℕ)
    (old : History α) (t : Tape) :
    mapHistory f (sweep A P v n old t) =
      sweep B (mapParams f P) (f ∘ v) n (mapHistory f old) t := by
  induction t using tape_induct with
  | base =>
    change Array.map _ #[] = #[]
    rw [Array.map_empty]
  | step t a ih =>
    rw [sweep_push,sweep_push]
    simp only [mapHistory,Array.map_push,map_step H,map_history_get]
    unfold mapHistory at *
    rw [ih,sweep_size,sweep_size]

lemma map_row_comp (f : α → β) {γ : Type} (g : γ → α) (a : Row γ) :
    mapRow f (mapRow g a) = mapRow (f ∘ g) a := rfl

lemma map_outputRow (H : Morphism A B f) (c : Plan) (h : History α) (n : ℕ) :
    mapRow f (c.outputRow A h n) = c.outputRow B (mapHistory f h) n := by
  rw [Plan.outputRow,map_row_comp,Plan.outputRow]
  exact congrArg (fun g => mapRow g c.result) (funext fun i => map_cell H h i n)

lemma map_combineRow (H : Morphism A B f) (d : α) (n : ℕ) (p q : Row α) :
    mapRow f (combineRow A d n p q) =
      combineRow B (f d) n (mapRow f p) (mapRow f q) := by
  simp only [combineRow,H.addRow,H.scaleRow,H.literal]

def mapStage (f : α → β) (t : Stage α) : Stage β :=
  ⟨mapHistory f t.history,t.state.map (mapRow f)⟩

lemma map_advance (H : Morphism A B f) (c : Plan) (P : Params α) (a : Row α)
    (n : ℕ) (t : Stage α) :
    mapStage f (advance c A P a n t) =
      advance c B (mapParams f P) (mapRow f a) n (mapStage f t) := by
  have hv (z : Row α) : f ∘ output z = output (mapRow f z) := funext (map_output f z)
  simp only [advance,mapStage,Array.map_push,map_combineRow H,map_outputRow H,map_sweep H,
    hv,mapped_getD (mapRow f)]
  rfl

theorem map_iterate (H : Morphism A B f) (c : Plan) (P : Params α) (a : Row α) (n : ℕ) :
    mapStage f (iterate c A P a n) = iterate c B (mapParams f P) (mapRow f a) n := by
  induction n with
  | zero => simp [iterate,mapStage,first,mapHistory]
  | succ n ih => rw [iterate_succ,iterate_succ,map_advance H,ih]

end Circuit

end Arithmetic

end ThreeBody.Space
