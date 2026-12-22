import PlaneRatioFinal

/-! Elimination for arbitrary observations on one planar level. -/
namespace Three.PlanarAll
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelList PlaneGap PlaneRead Filter Topology
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Frame.Axes n} {f g : Phase} {r : Snapshot} {j d : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

theorem pivot (l : compatible n ℓ) (s : Finset ι) (F : ι → Phase) :
    ∃ b : Phase, b ∉ equationsOf (slice m h ℓ n) ∧
      ∀ r ∈ slice m h ℓ n, observe (relative r) b ≠ 0 →
        ∀ w, contact m r s.card (combo s F w) → combo s F w ∈ equationsOf (slice m h ℓ n) := by
  classical
  have p := (PlaneGap.properties m h l).2.2.2.2.1
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    by_cases u : ∀ i ∈ s, F i ∈ equationsOf (slice m h ℓ n)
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
    refine PlaneRatio.zero l ?_ e g.1 u
    rw [mix_erase m y]
    exact j z e g.2 w v

end
end Three.PlanarAll
