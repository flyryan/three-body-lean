import FreeDirectionsFinal

/-! An ordinary trace at zero angular momentum has height six away from the countable list. -/
namespace Three.ZeroPlane
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction LevelChart FreeDirections
variable {m : Data} {h : ℝ} {r : Snapshot} {T S : Set Snapshot} {n : V ℝ} {w : Coord}


lemma triangle (u : lift m h 0 w r) : area r ≠ 0 := by
  intro b
  apply u.2.1
  rw [Frame.area2,map_dot,read_area u.1.1,b,zero_dot]

lemma whole (k : r ∈ m.shell h 0) (a : area r ≠ 0)
    (v : ¬ ∃ S ∈ catalogue m h, r ∈ S) (e : Family.Envelope m h (Trace.hull m r) T) :
    T = m.shell h 0 := by
  have j := Trace.seed k.1
  have i := e.sub j
  have f : FreeDirections.Free m h T := ⟨e.level,⟨r,i,a⟩,e.free ⟨r,j,a⟩⟩
  exact FreeDirections.full v f e.prime e.persists e.closed i

lemma six (k : r ∈ m.shell h 0) (a : area r ≠ 0)
    (v : ¬ ∃ S ∈ catalogue m h, r ∈ S) : (cartEquations (Trace.hull m r)).height = 6 := by
  have s := Trace.level k
  have p := Trace.cart_prime k
  have u := Trace.persistent m r
  obtain ⟨T,e,_⟩ := Family.envelope s p u
  have g := (e.whole_iff s p u).mp (whole k a v e)
  rcases Trace.hull_zero k with t|t
  · exact t
  rcases g with y|⟨y,_⟩
  · rw [y] at t
    norm_num at t
  have j := t.trans y
  norm_num at j

end
end Three.ZeroPlane
