import ImpulseGeometryFixed

/-! Injectivity of the nine first variations on the eight-dimensional slice. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}
variable {p : State} {i : Fin 8 → ℝ} {A : Point → Point} {e : Edge} {c : Edge → ℝ}

/-- Noncollinearity and positive heights suffice. Here the map A can even
be arbitrary. The three speed derivatives force velocity to stay fixed
along the full straight line in the selected slice. -/
theorem kernel (h : edgeAt p.2 .x ×₃ edgeAt p.2 .y ≠ 0)
    (k : ∀ e, 0 < height A e p) (w : ∀ e, c e ≠ 0)
    (sw : ∀ e, HasDerivAt (fun t : ℝ => weight c e (p + t • slice p.2 i)) 0 0)
    (sd : ∀ e, HasDerivAt (fun t : ℝ => shift A e (p + t • slice p.2 i)) 0 0)
    (sh : ∀ e, HasDerivAt (fun t : ℝ => height A e (p + t • slice p.2 i)) 0 0) :
    i=0 := by
  have vel (e) : edgeAt p.2 e ⋆₃ edgeAt (slice p.2 i).2 e=0 := by
    have g := speed_rate (edge_path (line p.2 (slice p.2 i).2) e)
      (by simpa using velocity_edges h e) (w e) (sw e)
    simpa using g
  obtain ⟨l,m,n,o⟩ := speed_zero h vel
  have phi (t : ℝ) : p + t • slice p.2 i = advance p (slice p.2 i).1 t := by
    exact Prod.ext rfl (by change p.2 + t • (slice p.2 i).2 = p.2; rw [l,smul_zero,add_zero])
  have pos (e) : ∃ r : ℝ, edgeAt (slice p.2 i).1 e = r • edgeAt p.2 e :=
    read_position (velocity_edges h e) (k e) (by simpa only [phi] using sd e)
      (by simpa only [phi] using sh e)
  obtain ⟨a,b,d,f,g⟩ := position_zero h pos
  funext u
  fin_cases u
  · exact a
  · exact b
  · exact d
  · exact f
  · exact g
  · exact m
  · exact n
  · exact o

end
end Three.ImpulseGeometry
