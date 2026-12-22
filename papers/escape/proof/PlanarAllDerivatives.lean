import PlanarAllTest

/-! Actual derivatives on the motion. The number of observations is sharp for independent lists. -/
namespace Three.PlanarAll
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelList PlaneGap PlaneRead Filter Topology
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Frame.Axes n} {f g : Phase} {r : Snapshot} {j d : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

variable [Fintype ι] {F : ι → Phase} {N : ℕ}

def decides (h : ℝ) (ℓ n : V ℝ) (m : Data) (F : ι → Phase)
    (Q V₀ : ℝ → Triple) (s : ℝ) (N : ℕ) :=
  ∀ w : ι → ℝ, (∀ j < N, iteratedDeriv j (Window.along Q V₀ (blend sc F w)) s = 0) ↔
    ∀ r ∈ slice m h ℓ n, observe (relative r) (blend sc F w) = 0

theorem decides_iff (a : m.CartesianMotion I Q V₀) (j : s ∈ I) :
    decides h ℓ n m F Q V₀ s N ↔
    sufficient m.derivative (observe (relative (Q s,V₀ s))) sc F
      (equationsOf (slice m h ℓ n)) N := by
  unfold decides sufficient quiet
  simp_rw [Window.actual a j]
  apply forall_congr'
  intro w
  apply iff_congr Iff.rfl
  exact ⟨fun b _ ⟨r,u,e⟩ => e ▸ b r u,fun b r u => b _ ⟨r,u,rfl⟩⟩

theorem derivatives (m : Data) (h : ℝ) (l : compatible n ℓ) (F : ι → Phase) :
    ∃ b : Phase, b ∉ equationsOf (slice m h ℓ n) ∧
      ∀ {I Q V₀ s}, m.CartesianMotion I Q V₀ → s ∈ I → (Q s,V₀ s) ∈ slice m h ℓ n →
        observe (relative (Q s,V₀ s)) b ≠ 0 → ∀ N, Fintype.card ι ≤ N →
          decides h ℓ n m F Q V₀ s N := by
  obtain ⟨b,w,t⟩ := PlanarAll.common m h l F
  refine ⟨b,w,?_⟩
  intro I Q V₀ s u a v j N k
  rw [decides_iff u a]
  intro z
  exact ⟨fun d => (t _ v j z).mp (fun i e => d i (e.trans_le k)),fun f => vanishing l f v _⟩

theorem minimum (a : m.CartesianMotion I Q V₀) (j : s ∈ I)
    (v : (Q s,V₀ s) ∈ slice m h ℓ n) (d : separates sc F (equationsOf (slice m h ℓ n)))
    (u : decides h ℓ n m F Q V₀ s N) : Fintype.card ι ≤ N :=
  PlanarAll.least v d ((decides_iff a j).mp u)

end
end Three.PlanarAll
