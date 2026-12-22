import LevelListTest

/-! True time derivatives decide identities on the entire joint level, including energy zero. -/
namespace Three.LevelList
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelRatio Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {f g : Phase} {r : Snapshot} {n : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


variable [Fintype ι] {F : ι → Phase}

def reads (h : ℝ) (ℓ : V ℝ) (m : Data) (F : ι → Phase)
    (Q V₀ : ℝ → Triple) (s : ℝ) (n : ℕ) :=
  ∀ w : ι → ℝ, (∀ j < n, iteratedDeriv j (Window.along Q V₀ (blend sc F w)) s = 0) ↔
    ∀ r ∈ m.shell h ℓ, observe (relative r) (blend sc F w) = 0

theorem read_iff (a : m.CartesianMotion I Q V₀) (j : s ∈ I) :
    reads h ℓ m F Q V₀ s n ↔
    sufficient m.derivative (observe (relative (Q s,V₀ s))) sc F
      (equationsOf (m.shell h ℓ)) n := by
  unfold reads sufficient quiet
  simp_rw [Window.actual a j]
  apply forall_congr'
  intro w
  apply iff_congr Iff.rfl
  exact ⟨fun b _ ⟨r,u,e⟩ => e ▸ b r u,fun b r u => b _ ⟨r,u,rfl⟩⟩

theorem physical (m : Data) (h : ℝ) (l : ℓ ≠ 0) (F : ι → Phase) :
    ∃ b : Phase, b ∉ equationsOf (m.shell h ℓ) ∧
      ∀ {I Q V₀ s}, m.CartesianMotion I Q V₀ → s ∈ I → (Q s,V₀ s) ∈ m.shell h ℓ →
        observe (relative (Q s,V₀ s)) b ≠ 0 → ∀ n, Fintype.card ι ≤ n →
          reads h ℓ m F Q V₀ s n := by
  obtain ⟨b,w,t⟩ := common m h l F
  refine ⟨b,w,?_⟩
  intro I Q V₀ s u a v j n k
  rw [read_iff u a]
  intro z
  exact ⟨fun d => (t _ v j z).mp (fun i e => d i (e.trans_le k)),fun f => flat f v _⟩

theorem minimum (a : m.CartesianMotion I Q V₀) (j : s ∈ I)
    (v : (Q s,V₀ s) ∈ m.shell h ℓ) (d : separates sc F (equationsOf (m.shell h ℓ)))
    (u : reads h ℓ m F Q V₀ s n) : Fintype.card ι ≤ n :=
  least v d ((read_iff a j).mp u)

end
end Three.LevelList
