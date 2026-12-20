import ZeroPlaneMotion

/-! The exceptional list characterizes failure of the physical conclusion. -/
namespace Three.ZeroPlane
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction LevelChart FreeDirections
variable {m : Data} {h : ℝ} {r : Snapshot} {T S : Set Snapshot} {n : V ℝ} {w : Coord}


lemma upper (m : Data) (h : ℝ) (j : n ≠ 0) :
    (cartEquations (Curve.flat m h n)).height ≤ 6 := by
  by_contra! v
  obtain ⟨_,⟨q,d⟩,_⟩ := Curve.represents v.le j (Set.Subset.refl _)
  exact v.not_ge ((Ideal.height_mono q.1.2).trans d.le)

theorem height_of_motion {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}
    (a : m.CartesianMotion I Q V₀) (z : s ∈ I) (e : (Q s,V₀ s) = r)
    (k : r ∈ m.shell h 0) (j : n ≠ 0)
    (b : cartEquations (Trace.arc I Q V₀) = cartEquations (Curve.flat m h n)) :
    (cartEquations (Trace.hull m r)).height = 6 := by
  rw [(Trace.same_equations a z).1,e] at b
  refine le_antisymm ?_ (fixed_lower (Trace.level k) (Trace.cart_prime k) (Trace.in_plane k))
  rw [b]
  exact upper m h j

theorem sharp (p : Physical m h n r) :
    (cartEquations (Trace.hull m r)).height = 6 := by
  obtain ⟨I,Q,V₀,z,e,d⟩ := p.2.2.1
  exact height_of_motion d z e p.2.1.1 p.1 (p.2.2.2.1 d z e).2.2.1

theorem iff_physical (k : r ∈ m.shell h 0) (a : area r ≠ 0) :
    Physical m h (area r) r ↔ ¬ ∃ S ∈ catalogue m h, r ∈ S :=
  ⟨fun p => avoids k (sharp p),fun v => ((iff_avoid k a).mpr v).2.2⟩

end
end Three.ZeroPlane
