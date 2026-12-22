import LevelListMix

/-! One extra scalar test suffices at each elimination, with a common polynomial exception. -/
namespace Three.LevelList
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelRatio Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {f g : Phase} {r : Snapshot} {n : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem pivot (l : ℓ ≠ 0) (s : Finset ι) (F : ι → Phase) :
    ∃ b : Phase, b ∉ equationsOf (m.shell h ℓ) ∧
      ∀ r ∈ m.shell h ℓ, observe (relative r) b ≠ 0 →
        ∀ w, contact m r s.card (combo s F w) → combo s F w ∈ equationsOf (m.shell h ℓ) := by
  classical
  have p := (m.shell_minimal h ℓ).1.1
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    by_cases u : ∀ i ∈ s, F i ∈ equationsOf (m.shell h ℓ)
    · exact ⟨1,p.one_notMem,fun _ _ _ _ _ =>
        Ideal.sum_mem _ fun i j => Ideal.mul_mem_left _ _ (u i j)⟩
    push Not at u
    obtain ⟨i,y,a⟩ := u
    obtain ⟨b,k,j⟩ := ih _ (Finset.erase_ssubset y) (fun t => LevelRatio.bracket m (F i) (F t))
    refine ⟨F i * b,p.mul_notMem a k,?_⟩
    intro z e g w d
    rw [map_mul,mul_ne_zero_iff] at g
    rw [← Finset.card_erase_add_one y] at d
    have v := reduce d (F i)
    have u := at_point d
    rw [mix_erase m y] at v
    refine LevelRatio.zero l ?_ e g.1 u
    rw [mix_erase m y]
    exact j z e g.2 w v

end
end Three.LevelList
