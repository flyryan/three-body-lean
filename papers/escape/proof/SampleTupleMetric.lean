import SampleTupleRow

/-! The Euclidean norm on a three-vector and each physical distance. -/
namespace Three.SampleTuple
noncomputable section
open RealPhase SampleTerm
variable {ι κ : Type}


namespace Row

variable {w z : Input ι (V ℝ)} {X : Input ι Point}

theorem dot (a : Row w) (b : Row z) :
    Term (fun s t x => w s t x ⋆₃ z s t x) :=
  (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))

theorem cross (a : Row w) (b : Row z) :
    Row (fun s t x => w s t x ×₃ z s t x) := by
  intro i
  fin_cases i
  · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
  exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))

theorem edge (a : Row X) (i : Edge) :
    Row (fun s t x => edgeAt (X s t x) i) :=
  fun j => a.poly (coords i j)

theorem length (a : Row X) (i : Edge) :
    Term (fun s t x => RealPhase.dist (X s t x) i) :=
  ((a.edge i).dot (a.edge i)).sqrt

theorem clear (a : Row X) :
    SampleTerm.Rule (fun s t x => Apart (X s t x)) := by
  let _ : Fintype Edge := ⟨{.x,.y,.z},by intro e; cases e <;> simp⟩
  exact SampleTerm.Rule.all (P:=fun i s t x => RealPhase.dist (X s t x) i ≠ 0)
    fun i => (a.length i).ne (Term.const 0)

end Row

end
end Three.SampleTuple
