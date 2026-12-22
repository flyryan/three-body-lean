import LineCatalogLevel

/-! The fixed-level classification for any positive masses, any energy and any angular momentum vector. -/
namespace Three.LineCatalog
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {b r : Snapshot} {S : Set Snapshot}


def list (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot) :=
  if ℓ=0 then RayForms.built m h S else ApsisBlocks.built m h ℓ S

theorem fixed :
    (S ⊆ m.shell h ℓ ∧ m.algebraicOnEnergy h S ∧ Straight S ∧ m.Persists S) ↔
    list m h ℓ S := by
  unfold list
  by_cases v : ℓ=0
  · rw [ite_eq_left v,v]
    exact RayForms.classify
  rw [ite_eq_right v]
  exact ApsisBlocks.classify v

def described (m : Data) (S : Set Snapshot) :=
  ∀ h ℓ, list m h ℓ (S ∩ m.shell h ℓ)

theorem classify (a : ∀ r∈S, m.Valid r) :
    (algebraicSlices m S ∧ Straight S ∧ m.Persists S) ↔ described m S := by
  constructor
  · rintro ⟨z,u,p⟩ h ℓ
    exact fixed.mp ⟨Set.inter_subset_right,z h ℓ,fun _ i => u _ i.1,persists p⟩
  intro e
  have g (r) (i : r∈S) : r∈S ∩ m.shell (m.energy r.1 r.2) (m.angular r.1 r.2) :=
    ⟨i,a r i,rfl,rfl⟩
  have t (h ℓ) := (fixed.mpr (e h ℓ)).2
  refine ⟨fun h ℓ => (t h ℓ).1,fun r i => (t _ _).2.1 r (g _ i),?_⟩
  intro I q v c s w i j k
  exact ((t _ _).2.2 c i j (g _ k)).1

end
end Three.LineCatalog
