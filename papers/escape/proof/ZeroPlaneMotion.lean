import ZeroPlaneFlight

/-! Consequences of the all-degree assertion for every ordinary arc through one launch. -/
namespace Three.ZeroPlane
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction LevelChart FreeDirections
variable {m : Data} {h : ℝ} {r : Snapshot} {T S : Set Snapshot} {n : V ℝ} {w : Coord}


def Physical (m : Data) (h : ℝ) (n : V ℝ) (r : Snapshot) :=
  n ≠ 0 ∧ r ∈ Curve.flat m h n ∧
  (∃ I Q V₀, (0:ℝ) ∈ I ∧ (Q 0,V₀ 0) = r ∧ m.CartesianMotion I Q V₀) ∧
  (∀ {I Q V₀ s}, m.CartesianMotion I Q V₀ → s ∈ I → (Q s,V₀ s) = r →
    Trace.arc I Q V₀ ⊆ Curve.flat m h n ∧
    equationsOf (Trace.arc I Q V₀) = equationsOf (Curve.flat m h n) ∧
    cartEquations (Trace.arc I Q V₀) = cartEquations (Curve.flat m h n) ∧
    positionEquations (Trace.arc I Q V₀) = positionEquations (Curve.flat m h n)) ∧
  ∀ S : Set Snapshot, r ∈ S → m.Persists S → m.algebraicOnEnergy h S → Curve.flat m h n ⊆ S

theorem physical (k : r ∈ m.shell h 0) (t : (cartEquations (Trace.hull m r)).height = 6)
    (j : n ≠ 0) (b : Frame.inPlane n r) : Physical m h n r := by
  obtain ⟨I,Q,V₀,z,x,y,d⟩ := m.local_existence k.1
  exact ⟨j,⟨k,b⟩,⟨I,Q,V₀,z,Prod.ext x y,d⟩,fun u l e => on_motion k t j b u l e,
    fun _ a u c => contains k t j b a u c⟩

def Good (m : Data) (h : ℝ) (r : Snapshot) :=
  area r ≠ 0 ∧ (cartEquations (Trace.hull m r)).height = 6 ∧ Physical m h (area r) r

theorem iff_avoid (k : r ∈ m.shell h 0) (a : area r ≠ 0) :
    Good m h r ↔ ¬ ∃ S ∈ catalogue m h, r ∈ S := by
  refine ⟨fun v => avoids k v.2.1,fun v => ?_⟩
  have t := six k a v
  exact ⟨a,t,physical k t a (normal k)⟩

theorem generic (m : Data) (h : ℝ) : widespread m h 0 (Good m h) :=
  typical.mono (typical_avoid m h) fun _ v z j => (iff_avoid j.1 (triangle j)).mpr (v z j)

end
end Three.ZeroPlane
