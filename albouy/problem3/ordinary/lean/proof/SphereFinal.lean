import SphereFree

/-! Recover each state from a position comparison for the smallest preserved algebraic family through it. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}


theorem state (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4 ∨
      ℓ=0 ∧ (cartEquations S).height=(positionEquations S).height+5) (i : r∈m.shell h ℓ) :
    r∈S ↔ Place.positions (Trace.hull m r) ⊆ Place.positions S := by
  rw [←cover s p c u k (Trace.level i) (Trace.persistent m r)]
  exact ⟨Trace.smallest s c u,fun a => a (Trace.seed i.1)⟩

theorem recover (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : ¬algebraicRates S)
    (i : r∈m.shell h 0) :
    r∈S ↔ Place.positions (Trace.hull m r) ⊆ Place.positions S :=
  Sphere.state s p c u ((Sphere.choice s p u n).imp_right fun k => ⟨rfl,k⟩) i

theorem outside (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (v : C ⊆ m.shell h 0) (l : m.Persists C)
    (e : Place.positions C ⊆ Place.positions S) (w : ¬C ⊆ S) :
    algebraicRates S ∧ finiteRates S := by
  have g : algebraicRates S := by
    by_contra n
    exact w ((Sphere.free s p c u n v l).mpr e)
  exact ⟨g,rates_finite s p g⟩

end
end Three.Sphere
