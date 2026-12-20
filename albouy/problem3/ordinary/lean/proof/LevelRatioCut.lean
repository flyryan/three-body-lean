import OrientFinal

/-! Any new principal equation on the physical level makes a prime of height at most five through a real zero. -/
namespace Three.LevelRatio
noncomputable section
open RealPhase RealPhase.Data Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {f g : Phase} {r : Snapshot}


def cut (m : Data) (h : ℝ) (ℓ : V ℝ) (f : Phase) :=
  equationsOf (m.shell h ℓ) ⊔ Ideal.span {f}

theorem height (a : P ∈ (cut m h ℓ f).minimalPrimes) : P.height ≤ 5 := by
  let s := insert f (insert (m.H-sc h) (m.fixedVector ℓ))
  have y : P ∈ (Ideal.span s).minimalPrimes := by
    rw [show Ideal.span s = Ideal.span {f} ⊔ m.joint h ℓ from Ideal.span_insert f _,  sup_comm]
    have t := m.shell_minimal h ℓ
    refine ⟨⟨a.1.1,le_trans (sup_le_sup_right t.1.2 _) a.1.2⟩,?_⟩
    intro Q q z
    let _ := q.1
    obtain ⟨B,i,b⟩ := Ideal.exists_minimalPrimes_le ((le_sup_left.trans q.2) : m.joint h ℓ ≤ Q)
    rw [joint_unique i t] at b
    exact a.2 ⟨q.1,sup_le b (le_sup_right.trans q.2)⟩ z
  let _ := phase_noetherian
  apply le_trans (Ideal.height_le_encard_of_mem_minimalPrimes_span y)
  exact le_trans (Set.encard_insert_le _ _) (add_le_add_left (m.joint_count h ℓ) _)

theorem point (a : r ∈ m.shell h ℓ) (u : observe (relative r) f = 0) :
    cut m h ℓ f ≤ RingHom.ker (observe (relative r)) :=
  sup_le (fun _ j => RingHom.mem_ker.mpr (j _ ⟨r,a,rfl⟩))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr u)))

end
end Three.LevelRatio
