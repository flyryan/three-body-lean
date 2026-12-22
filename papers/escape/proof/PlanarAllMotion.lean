import PlanarAllLevels

/-! The equations on every physical arc, in phase, Cartesian and position coordinates. -/
namespace Three.PlanarAll
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelList PlaneGap PlaneRead Filter Topology
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Frame.Axes n} {f g : Phase} {r : Snapshot} {j d : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

theorem on_motion (p : complete m h ℓ n r)
    (u : m.CartesianMotion I Q V₀) (z : s ∈ I) (e : (Q s,V₀ s) = r) :
    Trace.arc I Q V₀ ⊆ slice m h ℓ n ∧
    equationsOf (Trace.arc I Q V₀) = equationsOf (slice m h ℓ n) ∧
    cartEquations (Trace.arc I Q V₀) = cartEquations (slice m h ℓ n) ∧
    positionEquations (Trace.arc I Q V₀) = positionEquations (slice m h ℓ n) := by
  rw [←whole p,Trace.exact_ideal u z,e,Trace.equations p.1.1.1]
  subst r
  exact ⟨Trace.contains_arc u z,rfl,Trace.same_equations u z⟩

theorem contains {S : Set Snapshot} (p : complete m h ℓ n r)
    (a : r ∈ S) (u : m.Persists S) (c : m.algebraicOnEnergy h S) :
    slice m h ℓ n ⊆ S := by
  obtain ⟨I,Q,V₀,z,x,y,d⟩ := m.local_existence p.1.1.1
  have e : (Q 0,V₀ 0) = r := Prod.ext x y
  have h₀ := (on_motion p d z e).2.2.1
  obtain ⟨_,f,g⟩ := c
  intro q v
  refine (g q v.1.1).mpr ⟨v.1.2.1,fun i => ?_⟩
  have l : f i ∈ cartEquations (Trace.arc I Q V₀) := by
    rintro _ ⟨w,o,rfl⟩
    exact ((g _ (Trace.valid d _ (Trace.holds o))).mp (u d z o (by rw [e];exact a))).2 i
  rw [h₀] at l
  exact l q v

end
end Three.PlanarAll
