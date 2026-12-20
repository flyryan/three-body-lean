import LevelRatioFinal

/-! Eliminating one observable uses one derivative of the original combination. -/
namespace Three.LevelList
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelRatio Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {f g : Phase} {r : Snapshot} {n : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


def contact (m : Data) (r : Snapshot) (n : ℕ) (f : Phase) :=
  quiet m.derivative (observe (relative r)) n f

theorem iter_sub (m : Data) (f g : Phase) (n : ℕ) :
    m.derivative^[n] (f-g) = m.derivative^[n] f - m.derivative^[n] g := by
  induction n with
  | zero => rfl
  | succ n j => simp only [Function.iterate_succ_apply',j,m.law.sub]

theorem reduce (d : contact m r (n+1) f) (g : Phase) :
    contact m r n (LevelRatio.bracket m g f) := by
  intro j a
  have b : contact m r j f := fun k v => d k (by omega)
  have t : contact m r j (m.derivative f) := fun k v => d (k+1) (by omega)
  have w : jet m.derivative (observe (relative r)) j (m.derivative f)=0 := d (j+1) (by omega)
  have e := d j (by omega)
  unfold jet LevelRatio.bracket
  rw [iter_sub,map_sub]
  exact sub_eq_zero.mpr ((jet_product m.law t g).trans (by
    rw [w,mul_zero]
    exact (show jet m.derivative (observe (relative r)) j (m.derivative g * f) = 0 by
      rw [jet_product m.law b,e,mul_zero]).symm))

theorem at_point (d : contact m r (n+1) f) : observe (relative r) f = 0 :=
  d 0 (by omega)

end
end Three.LevelList
