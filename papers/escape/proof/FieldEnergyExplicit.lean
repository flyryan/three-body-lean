import FieldEnergyCertificate

/-! An exact admissible size for each prescribed nonzero energy, of either sign. -/
namespace Three.FieldEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


def chooseSize (m : Data) (p : State) (h : ℝ) :=
  ScaleFamily.potential m p * ScaleScalar.factor / |h|

theorem choice (b : ScaleScalar.Mass A m) (u : Geometry A q v)
    (e : ImpulseBridge.Eligible m (q,v)) (k : h ≠ 0) :
    AtSize A m (q,v) h (chooseSize m (q,v) h) := by
  have j := (ScaleFamily.positive e).2
  have s : 0 < ScaleScalar.factor := lt_trans (by norm_num) decimal.1
  have t : ScaleScalar.factor < 1 := lt_trans decimal.2 (by norm_num)
  have a := mul_pos j s
  have w := mul_lt_of_lt_one_right j t
  have r := potential b u
  have D : 0 < chooseSize m (q,v) h := div_pos a (abs_pos.mpr k)
  have H := lt_or_gt_of_ne k
  rcases H with H | H
  · have c : h * chooseSize m (q,v) h = -ScaleFamily.potential m (q,v) * ScaleScalar.factor := by
      rw [chooseSize,abs_of_neg H]
      field_simp
    apply certifies b u e ⟨D,by rw [c,neg_mul];linarith⟩
    rw [c]
    apply ScaleScalar.irrational
    simpa only [zero_add] using
      (ScaleScalar.affine (zero_mem A) (neg_mem r) (neg_ne_zero.mpr j.ne'))
  · have c : h * chooseSize m (q,v) h = ScaleFamily.potential m (q,v) * ScaleScalar.factor := by
      rw [chooseSize,abs_of_pos H]
      field_simp
    apply certifies b u e ⟨D,by rw [c];linarith⟩
    rw [c]
    apply ScaleScalar.irrational
    simpa only [zero_add] using (ScaleScalar.affine (zero_mem A) r j.ne')

end
end Three.FieldEnergy
