import RulerForceRatio

/-! A central configuration on the chosen line contracts under the force. The proof distinguishes all three choices of the middle body. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : ℝ}


def central (m : Data) (t : ℝ) :=
  t≠0 ∧ 1+t≠0 ∧ rightForce m t=t*leftForce m t

lemma Alike.central (b : Alike m r t) (v : m.Valid r) : central m t := by
  obtain ⟨a,d⟩ := nonzero b.pos v
  obtain ⟨u,w⟩ := direct m b.pos
  have k := b.acc
  rw [u,w,smul_smul] at k
  have e := smul_left_injective ℝ (x_ne v) k
  rw [mul_left_comm t] at e
  exact ⟨a,d,mul_left_cancel₀ (positive_factor v).ne' e⟩

lemma fp (p : 0<t) : 0<unitForce t := div_pos p (pow_pos (abs_pos.mpr p.ne') _)
lemma fn (p : t<0) : unitForce t<0 := div_neg_of_neg_of_pos p (pow_pos (abs_pos.mpr p.ne) _)

lemma central.sign (c : central m t) : leftForce m t<0 := by
  have w := c.2.2
  rcases lt_or_gt_of_ne c.1 with l|l
  · rcases lt_or_gt_of_ne c.2.1 with v|v
    · have k : 0<rightForce m t := by
        rw [rightForce]
        exact sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg (add_pos m.h₂ m.h₃) (fn l))
          (sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg m.h₁ (fn v)) m.h₁)))
      by_contra! e
      exact k.not_ge (w.trans_le (mul_nonpos_of_nonpos_of_nonneg l.le e))
    rw [leftForce]
    linarith [mul_neg_of_pos_of_neg m.h₃ (fn l),mul_pos m.h₃ (fp v),m.h₁,m.h₂]
  have g : leftForce m t+rightForce m t<0 := by
    rw [leftForce,rightForce]
    linarith [m.h₂,mul_pos m.h₂ (fp l),mul_pos (add_pos m.h₁ m.h₃) (fp (add_pos one_pos l))]
  rw [w] at g
  by_contra! e
  exact g.not_ge (add_nonneg e (mul_nonneg l.le e))

end
end Three.Ruler
