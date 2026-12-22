import IsoEqualFinal

/-! The complete difference-five test on zero-angular prime preserved families. -/
namespace Three.IsoStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


open scoped Classical

def five (S : Set Snapshot) :=
  (cartEquations S).height=(positionEquations S).height+5

theorem linear (e : S ⊆ m.shell h 0) (a : (cartEquations S).IsPrime) (u : m.Persists S)
    (l : Straight S) : five S ↔ ¬Euler m S := by
  rw [five,Collinear.free_iff e a (l.fixed e (first_order (fun _ i=>(e i).1) u)),
    LinePhysical.euler_iff e a u l]

theorem family (e : S ⊆ m.shell h 0) (a : (cartEquations S).IsPrime) (u : m.Persists S) :
    five S ↔ if Straight S then ¬Euler m S else m.isosceles S ∧ ¬Equal S := by
  split
  · exact linear e a u ‹_›
  rename_i k
  have n : ∃ r∈S,area r≠0:=by by_contra! z;exact k z
  exact exact_fifth e a u n

end
end Three.IsoStart
