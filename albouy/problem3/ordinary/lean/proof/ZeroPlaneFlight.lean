import ZeroPlaneSaturated

/-! Newtonian motions and the two polynomial coordinate conventions. -/
namespace Three.ZeroPlane
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction LevelChart FreeDirections
variable {m : Data} {h : ℝ} {r : Snapshot} {T S : Set Snapshot} {n : V ℝ} {w : Coord}


variable {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

theorem on_motion (k : r ∈ m.shell h 0)
    (t : (cartEquations (Trace.hull m r)).height = 6)
    (j : n ≠ 0) (b : Frame.inPlane n r)
    (u : m.CartesianMotion I Q V₀) (z : s ∈ I) (e : (Q s,V₀ s) = r) :
    Trace.arc I Q V₀ ⊆ Curve.flat m h n ∧
    equationsOf (Trace.arc I Q V₀) = equationsOf (Curve.flat m h n) ∧
    cartEquations (Trace.arc I Q V₀) = cartEquations (Curve.flat m h n) ∧
    positionEquations (Trace.arc I Q V₀) = positionEquations (Curve.flat m h n) := by
  rw [←whole_plane k t j b,Trace.exact_ideal u z,e,Trace.equations k.1]
  subst r
  exact ⟨Trace.contains_arc u z,rfl,Trace.same_equations u z⟩

theorem contains (k : r ∈ m.shell h 0)
    (t : (cartEquations (Trace.hull m r)).height = 6)
    (j : n ≠ 0) (b : Frame.inPlane n r)
    (a : r ∈ S) (u : m.Persists S) (c : m.algebraicOnEnergy h S) :
    Curve.flat m h n ⊆ S := by
  obtain ⟨I,Q,V₀,z,x,y,d⟩ := m.local_existence k.1
  have e : (Q 0,V₀ 0) = r := Prod.ext x y
  have h₀ := (on_motion k t j b d z e).2.2.1
  obtain ⟨_,f,g⟩ := c
  intro q v
  refine (g q v.1.1).mpr ⟨v.1.2.1,fun i => ?_⟩
  have l : f i ∈ cartEquations (Trace.arc I Q V₀) := by
    rintro _ ⟨w,o,rfl⟩
    exact ((g _ (Trace.valid d _ (Trace.holds o))).mp (u d z o (by rw [e];exact a))).2 i
  rw [h₀] at l
  exact l q v

end
end Three.ZeroPlane
