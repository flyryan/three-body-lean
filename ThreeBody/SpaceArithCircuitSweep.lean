module

public import ThreeBody.SpaceArithCircuitStep

/-! # A single pass appends one coefficient to every instruction history -/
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

/-- The previous columns are kept. In the new column every product
may read the new and earlier coefficients of its two operands. -/
def sweep (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ)
    (old : History α) (t : Tape) : History α :=
  t.foldl (fun h ins =>
    let a := ins.step A P v n h
    h.push ((old.getD h.size #[]).push a)) #[]

lemma sweep_push (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ)
    (old : History α) (t : Tape) (a : Instruction) :
    sweep A P v n old (t.push a) =
      let h := sweep A P v n old t
      h.push ((old.getD h.size #[]).push (a.step A P v n h)) := by
  rw [sweep,Array.foldl_push]
  rfl

lemma sweep_size (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ)
    (old : History α) (t : Tape) : (sweep A P v n old t).size = t.size := by
  induction t using tape_induct with
  | base => rfl
  | step t a ih => rw [sweep_push,Array.size_push,Array.size_push,ih]

noncomputable def reference (M : Masses) (e δ : ℝ) (u : ℕ → Sphere) (m : ℕ) (t : Tape) :
    Array ℝ[X] :=
  run formalOps (formalParams M e δ) (realPrefix u m) t

variable {old : History α} {u : ℕ → Sphere}

theorem sweep_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v (u n)) (hn : n ≤ m) (t : Tape)
    (hc : Covers A Rel n old (reference M e δ u m t)) :
    Covers A Rel (n+1) (sweep A P v n old t) (reference M e δ u m t) := by
  unfold reference at *
  induction t using tape_induct with
  | base =>
    intro i hi
    rw [run_size] at hi
    simp at hi
  | step t a ih =>
    rw [run_push] at hc
    have hx := ih hc.prefix
    have hs : (sweep A P v n old t).size =
        (run formalOps (formalParams M e δ) (realPrefix u m) t).size := by
      rw [run_size,sweep_size]
    have ha := a.step_spec H hp hv hn hx hs
    rw [run_push,sweep_push]
    apply hx.push hs
    rw [hs]
    exact hc.last.push ha

end Circuit

end Arithmetic

end ThreeBody.Space
