module

public import ThreeBody.SpaceArithCircuitSweep
public import ThreeBody.SpaceArithCircuitCompile

/-! # Read the stored outputs as a coefficient of the specified vector field -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

open Polynomial
variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}
  {n m i j k : ℕ}

lemma output_input (v : Coord → α) (i : Coord) : output (input v) i = v i := by
  rcases i with ⟨i,j,k⟩|i
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  fin_cases i <;> rfl

lemma input_output (v : Row α) : input (output v) = v := rfl

/-- All 26 output indices are stored once, before coefficient generation. -/
structure Plan where
  instructions : Tape
  result : Row ℕ
  realizes : ∀ i, address instructions (output result i) = target i

def plan : Plan where
  instructions := program
  result := input location
  realizes i := by rw [output_input]; exact (location_spec i).2

theorem Plan.spec (c : Plan) (A : Ops α) (P : Params α) (v : Coord → α) (i : Coord) :
    read A (run A P v c.instructions) (output c.result i) = field A P v i := by
  rw [← eval_address,c.realizes,target_spec]

def Plan.outputRow (c : Plan) (A : Ops α) (h : History α) (n : ℕ) : Row α :=
  mapRow (fun j => cell A h j n) c.result

theorem Plan.output_spec (c : Plan) (H : Models A Rel) {u : ℕ → Sphere} {h : History α}
    (hc : Covers A Rel (n+1) h (reference M e δ u n c.instructions))
    (hs : h.size = c.instructions.size) :
    RelRow Rel (c.outputRow A h n) (sampleField M e u n) := by
  have he : h.size = (reference M e δ u n c.instructions).size := by
    rw [reference,run_size,hs]
  rw [← input_output (c.outputRow A h n)]
  apply Tracks.input_spec
  intro i
  have ht := hc.valid H he (output c.result i) n (Nat.lt_succ_self n)
  rw [reference,c.spec,formal_coeff] at ht
  rw [Plan.outputRow,← map_output (fun j => cell A h j n)]
  exact ht

end Circuit

end Arithmetic

end ThreeBody.Space
