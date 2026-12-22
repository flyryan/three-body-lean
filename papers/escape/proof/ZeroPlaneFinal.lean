import ZeroPlaneSharp

/-! At any real energy and zero angular momentum, the only generic autonomous equations are those of the full level in one plane. -/
namespace Three.ZeroPlane
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction LevelChart FreeDirections
variable {m : Data} {h : ℝ} {r : Snapshot} {T S : Set Snapshot} {n : V ℝ} {w : Coord}


theorem typical_plane (m : Data) (h : ℝ) :
    widespread m h 0 (fun r => Physical m h (area r) r) :=
  typical.mono (generic m h) fun _ p r g => (p r g).2.2

theorem prescribe (m : Data) (h : ℝ) : ∃ r, Physical m h (area r) r := by
  obtain ⟨_,r,_,a⟩ := LevelChart.choose (typical_plane m h)
  exact ⟨r,a⟩

theorem dense (m : Data) (h : ℝ) :
    equationsOf {r ∈ m.shell h 0 | Physical m h (area r) r} = equationsOf (m.shell h 0) :=
  zariski (typical_plane m h)

theorem arc_iff {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}
    (u : m.CartesianMotion I Q V₀) (z : s ∈ I) (e : (Q s,V₀ s) = r)
    (k : r ∈ m.shell h 0) (j : n ≠ 0) (b : Frame.inPlane n r) (a : area r ≠ 0) :
    cartEquations (Trace.arc I Q V₀) = cartEquations (Curve.flat m h n) ↔
      ¬ ∃ S ∈ catalogue m h, r ∈ S :=
  ⟨fun d => avoids k (height_of_motion u z e k j d),
    fun v => (on_motion k (six k a v) j b u z e).2.2.1⟩

theorem gap (k : r ∈ m.shell h 0) (j : n ≠ 0) (b : Frame.inPlane n r) :
    Physical m h n r ∨ 8 ≤ (cartEquations (Trace.hull m r)).height :=
  (Trace.hull_zero k).imp_left fun t => physical k t j b

end
end Three.ZeroPlane
