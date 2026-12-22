import EveryLevelMotion

/-! Single-motion density for every real energy and every nonzero angular momentum vector. -/
namespace Three.EveryLevel
noncomputable section
open RealPhase RealPhase.Data Filter Topology LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


def Physical (m : Data) (h : ℝ) (ℓ : V ℝ) (r : Snapshot) :=
  r ∈ m.shell h ℓ ∧
  (∃ I Q V₀, (0:ℝ) ∈ I ∧ (Q 0,V₀ 0) = r ∧ m.CartesianMotion I Q V₀) ∧
  (∀ {I Q V₀ s}, m.CartesianMotion I Q V₀ → s ∈ I → (Q s,V₀ s) = r →
    equationsOf (Trace.arc I Q V₀) = equationsOf (m.shell h ℓ) ∧
    cartEquations (Trace.arc I Q V₀) = cartEquations (m.shell h ℓ)) ∧
  ∀ S : Set Snapshot, r ∈ S → m.Persists S → m.algebraicOnEnergy h S →
    m.shell h ℓ ⊆ S ∧ ¬finiteRates S

theorem physical (p : complete m h ℓ r) : Physical m h ℓ r := by
  obtain ⟨I,Q,V₀,j,b,d,u⟩ := m.local_existence p.1.1
  refine ⟨p.1,⟨I,Q,V₀,j,Prod.ext b d,u⟩,fun a k e => on_motion p a k e,?_⟩
  intro S y g f
  have w := covers p S y g (by rw [p.1.2.1]; exact f)
  rwa [WeakRank.level,p.1.2.1,p.1.2.2] at w

theorem typical_launch (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    widespread m h ℓ (Physical m h ℓ) := by
  exact typical.mono (all_degrees m h l) (fun _ k z v => physical (k z v))

theorem prescribe (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    ∃ r, Physical m h ℓ r := by
  obtain ⟨r,d⟩ := one_launch m h l
  exact ⟨r,physical d⟩

theorem with_exclusion (l : ℓ ≠ 0) {f : Phase} (v : f ∉ equationsOf (m.shell h ℓ)) :
    ∃ r, Physical m h ℓ r ∧ observe (relative r) f ≠ 0 := by
  obtain ⟨_,r,_,p,j⟩ := LevelChart.outside (typical_launch m h l) v
  exact ⟨r,p,j⟩

theorem dense (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    equationsOf {r ∈ m.shell h ℓ | Physical m h ℓ r} = equationsOf (m.shell h ℓ) :=
  zariski (typical_launch m h l)

end
end Three.EveryLevel
