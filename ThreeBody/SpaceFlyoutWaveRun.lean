module

public import ThreeBody.SpaceFlyoutWaveMemo

/-! # Checked acceleration of the complete launch calculation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
namespace Formula

def run (f : Formula) (d : Request) (n : ℕ) : ℕ → Ball
  | 0 => seed n
  | i+1 =>
    let b := f.run d n i
    let u := memo (direct n (d.velocity n b) b)
    minus (margin n f.price) (u.evaluate n f.poly)

theorem run_eq (f : Formula) (d : Request) (n i : ℕ) :
    f.run d n i = f.iterate d n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,iterate,improve,ih]
    simp only [memo_eq,direct_eq]

end Formula

namespace Query

def run (d : Query) (n N rounds : ℕ) : Option Result :=
  if d.valid && (0 < n) then
    (proposal ⟨d.budget,N⟩).map fun f => report n (f.run (d.input n) n rounds)
  else none

theorem run_eq (d : Query) (n N i : ℕ) : d.run n N i = d.estimate n N i := by
  simp only [run,estimate,Formula.run_eq]

theorem run_ok {d : Query} {r : Result} {N i : ℕ} (h : d.run n N i = some r) :
    (∃! y : ℝ × ℝ, d.Fits y.1 y.2) ∧
    (∀ {p k : ℝ}, d.Fits p k → r.contains k) := by
  rw [run_eq] at h
  exact estimate_ok h

end Query

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
