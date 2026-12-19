import ReachRange

/-! Comparison via lifted position ideals extends to any set with differential vanishing ideal. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}


def free (ℓ : V ℝ) (S : Set Snapshot) :=
  (cartEquations S).height=(positionEquations S).height+4 ∨
    ℓ=0 ∧ ¬algebraicRates S

theorem comparison_of_flow (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C) :
    C⊆S ↔ lifted S≤lifted C := by
  rcases n with k|⟨rfl,g⟩
  · exact Reach.two s p c u k v l
  exact (Sphere.free s p c u g v l).trans (position_order s p c u g v)

theorem stable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (v : C ⊆ m.shell h ℓ) (l : m.Invariant (equationsOf C)) :
    C⊆S ↔ lifted S≤lifted C := by
  have j : m.Persists (Family.locus m C) := by
    apply (set_iff (S:=Family.locus m C) (m:=m) (fun _ j => j.1)
      (physical_closed (Family.level v) (Family.closed v))).mpr
    rw [Family.equations v]
    exact l
  refine ⟨fun i => real (Set.image_mono i),fun w => ?_⟩
  refine (Family.sub v).trans ((comparison_of_flow s p c u n (Family.level v) j).mpr ?_)
  rwa [lifted,lifted,Family.equations v]

theorem actual (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (v : C ⊆ m.shell h ℓ) (l : m.Invariant (equationsOf C)) :
    C⊆S ↔ Place.positions C⊆Place.positions S :=
  ⟨fun i => Set.image_mono i,fun i => (stable s p c u n v l).mpr (real i)⟩

end
end Three.Reach
