import FieldEnergyOriginal

/-! Every nonzero energy for all algebraic eligible templates and the two original energies explicitly. -/
namespace Three.FieldEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


open ImpulseSpan

theorem band (b : ScaleScalar.Mass A m) (k : h ≠ 0) {u : ℝ}
    (a : u ∈ A) (i : 6/7 ≤ u) :
    AtSize A m (points u,speeds) h (chooseSize m (points u,speeds) h) :=
  choice b (ScaleScalar.geometry (band_coords a)
    (rational_coords (LargeLaunch.rational_band 1).2)) (ImpulseSpan.eligible _ i) k

theorem both {ε : ℝ} (a : IsAlgebraic ℚ ε) (y : 0 < ε) :
    let d := 1+ε*ScaleScalar.factor
    Near ScaleScalar.first (points 1,speeds) (13/12) d ε ∧
    Near ScaleScalar.second (points 2,speeds) (93/80) d ε := by
  have s : ∀ i, speeds i ∈ A := rational_coords (LargeLaunch.rational_band 1).2
  have f := ScaleScalar.geometry (band_coords (one_mem A)) s
  have u := ScaleScalar.geometry (band_coords (show (2:ℝ) ∈ A by simp)) s
  dsimp only
  rw [←one,←two]
  exact ⟨nearby mass_first f (ImpulseSpan.eligible _ (by norm_num))
      (by rw [one];norm_num) (in_A.mpr a) y,
    nearby mass_second u (ImpulseSpan.eligible _ (by norm_num))
      (by rw [two];norm_num) (in_A.mpr a) y⟩

end
end Three.FieldEnergy
