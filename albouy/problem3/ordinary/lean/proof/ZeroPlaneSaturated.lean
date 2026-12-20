import ZeroPlaneExclusion

/-! Equality at height six determines the entire plane, including collinear states. -/
namespace Three.ZeroPlane
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction LevelChart FreeDirections
variable {m : Data} {h : ℝ} {r : Snapshot} {T S : Set Snapshot} {n : V ℝ} {w : Coord}


lemma saturated (k : r ∈ m.shell h 0) (t : (cartEquations (Trace.hull m r)).height = 6) :
    SpanSpace.saturated m h 0 (Trace.hull m r) := by
  have s := Trace.level k
  have p := Trace.cart_prime k
  have u := Trace.persistent m r
  have d := le_antisymm (Tilt.at_most_two s p t.le u) (Tilt.rank s p (Trace.in_plane k))
  exact (SpanSpace.classify s p (Trace.closed k)).mp ⟨u,by rw [d,t];norm_num⟩

theorem whole_plane (k : r ∈ m.shell h 0) (t : (cartEquations (Trace.hull m r)).height = 6)
    (j : n ≠ 0) (b : Frame.inPlane n r) : Trace.hull m r = Curve.flat m h n := by
  have g := Trace.keep_plane k.1 b
  refine Set.Subset.antisymm (fun _ x => ⟨Trace.level k x,g _ x⟩) ?_
  obtain ⟨z,y,a⟩ := six_triangle (Trace.level k) (Trace.cart_prime k) t.le (Trace.persistent m r)
  obtain ⟨c,e⟩ := Restriction.parallel j (g _ y)
  intro q i
  refine saturated k t z y q i.1 (SpanSpace.reduce a ?_)
  rw [e]
  exact SpanSpace.scaled i.2 c

lemma normal (k : r ∈ m.shell h 0) : Frame.inPlane (area r) r := by
  obtain ⟨_,a,t⟩ := Trace.state_plane k
  exact SpanSpace.normal a t

theorem equality (k : r ∈ m.shell h 0) (a : area r ≠ 0)
    (v : ¬ ∃ S ∈ catalogue m h, r ∈ S) : Trace.hull m r = Curve.flat m h (area r) :=
  whole_plane k (six k a v) a (normal k)

end
end Three.ZeroPlane
