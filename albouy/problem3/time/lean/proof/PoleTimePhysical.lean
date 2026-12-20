import PoleTimeGeneral

/-! At a fixed energy and angular momentum the exceptional launches are unchanged. -/
namespace Three.PoleTime
noncomputable section
open Filter Topology RealPhase
open Data
variable {m : Data} {S : Set Snapshot} {I : Set ℝ} {p v : ℝ → Triple}
variable {t s h : ℝ} {L : V ℝ}


theorem same (u : m.CartesianMotion I p v) (a : t ∈ I) (k : (p t,v t) ∈ m.shell h L) :
    Determines I p v (m.shell h L) ↔ EveryLevel.Physical m h L (p t,v t) := by
  have i : Trace.arc I p v ⊆ m.shell h L := by
    rintro _ ⟨s,b,rfl⟩
    exact (m.shell_real h L).2.1 u a b k
  have j : ∀ r ∈ m.shell h L, m.Valid r := fun _ w => w.1
  exact ⟨fun d => (LevelCriterion.arc u a k).mpr
    (to_cartesian u j (shell m h L) i d),fun e =>
    (explicit u i j (shell m h L)).mpr (e.2.2.1 u a rfl).1⟩

theorem catalogue (u : m.CartesianMotion I p v) (a : t ∈ I) (k : (p t,v t) ∈ m.shell h L) :
    Determines I p v (m.shell h L) ↔
      L ≠ 0 ∧ ¬∃ S ∈ Thin.catalogue m h L, (p t,v t) ∈ S :=
  (same u a k).trans (LevelCriterion.level_iff k)

def Timed (m : Data) (h : ℝ) (L : V ℝ) (r : Snapshot) :=
  r ∈ m.shell h L ∧
  (∃ I p v, (0:ℝ) ∈ I ∧ (p 0,v 0) = r ∧ m.CartesianMotion I p v) ∧
  ∀ ⦃I p v s⦄, m.CartesianMotion I p v → s ∈ I → (p s,v s) = r →
    Determines I p v (m.shell h L)

theorem equivalent {r : Snapshot} :
    Timed m h L r ↔ EveryLevel.Physical m h L r := by
  constructor
  · rintro ⟨k,⟨_,_,_,a,rfl,u⟩,d⟩
    exact (same u a k).mp (d u a rfl)
  intro e
  refine ⟨e.1,e.2.1,?_⟩
  rintro I p v s u a rfl
  exact (same u a e.1).mpr e

theorem typical (m : Data) (h : ℝ) (l : L ≠ 0) :
    LevelChart.widespread m h L (Timed m h L) := by
  have e : Timed m h L = EveryLevel.Physical m h L := funext fun _ => propext equivalent
  rw [e]
  exact EveryLevel.typical_launch m h l

end
end Three.PoleTime
