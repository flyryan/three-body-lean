module

public import ThreeBody.SpatialRationalData
public import ThreeBody.ExactReadings

/-! # Using the exact angular momentum test to discharge termination -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace Problem

variable (d : Problem)

def parameters (h : d.Valid) : Exact.Parameters :=
  ⟨d.a,d.b,d.c,d.g,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem parameters_ok (h : d.Valid) :
    (d.system h).physical = (d.parameters h).real := by
  simp only [system,System.physical,Number.val_known,parameters,Exact.Parameters.real]

def spin (h : d.Valid) : Bool :=
  (d.parameters h).hasSpin d.X d.V

theorem spin_ok (h : d.Valid) (hs : d.spin h = true) :
    (d.system h).Rotating (fromTrio d.X) (fromTrio d.V) := by
  rw [spin,Exact.Parameters.hasSpin,decide_eq_true_eq] at hs
  obtain ⟨i,j,hij⟩ := hs
  have he : ((d.parameters h).spin d.X d.V i j:ℝ) ≠ 0 := by exact_mod_cast hij
  rw [Exact.Parameters.spin_cast] at he
  rw [System.Rotating,fromTrio_ok,fromTrio_ok,parameters_ok]
  exact ⟨EuclideanSpace.single i 1,EuclideanSpace.single j 1,he⟩

/-- With a nonzero spin test the order search needs no limit. Otherwise
the caller can choose any finite number of levels. -/
def run (T ε : ℚ) (limit : ℕ) : Option Result :=
  if h : d.Valid then
    if he : 0 < ε then
      let s := d.system h
      let X := fromTrio d.X
      let V := fromTrio d.V
      if hs : d.spin h then
        some (s.predict X V (d.ordinary h) (d.spin_ok h hs) (known T) ε he)
      else s.ask X V (d.ordinary h) (known T) ε limit
    else none
  else none

theorem checked_input {T ε : ℚ} {limit : ℕ} {y : Result} (h : d.run T ε limit = some y) :
    d.Valid ∧ 0 < ε := by
  by_cases hv : d.Valid
  · by_cases he : 0 < ε
    · exact ⟨hv,he⟩
    simp [run,hv,he] at h
  simp [run,hv] at h

end Problem

end ThreeBody.Space.Enclosures
