import PoleTimePhysical

/-! A single Cartesian Newton arc with time as an independent observation variable. -/
namespace Three.PoleTime
noncomputable section
open Filter Topology RealPhase
open Data
variable {m : Data} {S : Set Snapshot} {I : Set ℝ} {p v : ℝ → Triple}
variable {t s h : ℝ} {L : V ℝ}


/-- Time may be included as a separate polynomial variable. The comparison
    is with all independent pairs (real time, state in the joint shell). -/
theorem ordinary (m : Data) (h : ℝ) (L : V ℝ) :
    (∃ I p v, m.CartesianMotion I p v ∧ (0:ℝ) ∈ I ∧ (p 0,v 0) ∈ m.shell h L ∧
      ∀ F : Sampled.Poly 1,
       (∀ t ∈ I, Sampled.point t (fun _ => (p t,v t)) F = 0) ↔
       ∀ s : ℝ, ∀ r ∈ m.shell h L, Sampled.point s (fun _ => r) F = 0) ↔ L ≠ 0 := by
  constructor
  · rintro ⟨I,p,v,a,j,k,q⟩
    exact ((catalogue a j k).mp q).1
  intro l
  obtain ⟨r,y⟩ := EveryLevel.prescribe m h l
  obtain ⟨z,⟨I,p,v,a,e,u⟩,d⟩ := equivalent.mpr y
  exact ⟨I,p,v,u,a,by rw [e];exact z,d u a e⟩

theorem exceptions (m : Data) (h : ℝ) (l : L ≠ 0) :
    ∃ C : Set (Set Snapshot), C.Countable ∧
      (∀ S ∈ C, S.Nonempty ∧ S ⊂ m.shell h L ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
        6 ≤ (cartEquations S).height) ∧
      (∀ r ∈ m.shell h L, (¬ Timed m h L r ↔ ∃ S ∈ C, r ∈ S)) ∧
      LevelChart.widespread m h L (fun r => ¬∃ S ∈ C, r ∈ S) := by
  have e : Timed m h L = EveryLevel.Physical m h L := funext fun _ => propext equivalent
  obtain ⟨C,a,b,d,j,_⟩ := LevelCriterion.exceptions m h l
  rw [e]
  exact ⟨C,a,b,d,j⟩

end
end Three.PoleTime
