module

public import ThreeBody.ExactReadings

/-! # Exact energy and scaled energy comparisons from rational input -/
@[expose] public section
open Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Sundman
variable {n : ℕ} (p : Parameters) {Q : Triple n}

/-- Compare twice the centered energy plus a rational offset plus a
rational multiple of the least binding energy at this size with zero. -/
def compareEnergy (Q V : Triple n) (s k : ℚ) : Ordering :=
  ordering (p.size V+s)
    (-2*p.gravity*p.ab/x Q) (-2*p.gravity*p.bc/y Q) (-2*p.gravity*p.ac/z Q)
    (k*p.gravity*p.weight) (x Q) (y Q) (z Q) (p.weight/p.size Q)

private lemma root_term (a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    -2*a*b/u^2*√(u^2) = -2*a*(b/u) := by
  rw [sqrt_sq hu]
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  field_simp

theorem compare_correct (V : Triple n) (s k : ℚ) (h : regular Q = true) :
    let e := 2*p.real.energyOf (embed Q) (embed V) + s +
      k*kappa p.real/√(p.real.spread (embed Q))
    (p.compareEnergy Q V s k = .lt ↔ e < 0) ∧
    (p.compareEnergy Q V s k = .eq ↔ e = 0) ∧
    (p.compareEnergy Q V s k = .gt ↔ 0 < e) := by
  have hx : 0 ≤ x Q := by unfold x dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hy : 0 ≤ y Q := by unfold y dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hz : 0 ≤ z Q := by unfold z dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hw : 0 ≤ p.weight := by
    have h' := (weight_pos p.real).le
    rw [← p.weight_cast] at h'
    exact_mod_cast h'
  have hi := size_pos p h
  have hr := ordering_iff (p.size V+s) (-2*p.gravity*p.ab/x Q)
    (-2*p.gravity*p.bc/y Q) (-2*p.gravity*p.ac/z Q) (k*p.gravity*p.weight)
    hx hy hz (div_nonneg hw hi.le)
  intro e
  have hh : (↑(p.size V+s):ℝ) + ↑(-2*p.gravity*p.ab/x Q)*√(x Q)
      + ↑(-2*p.gravity*p.bc/y Q)*√(y Q) + ↑(-2*p.gravity*p.ac/z Q)*√(z Q)
      + ↑(k*p.gravity*p.weight)*√(↑(p.weight/p.size Q)) = e := by
    push_cast
    rw [x_cast,y_cast,z_cast,p.gravity_cast,p.ab_cast,p.bc_cast,p.ac_cast,
      p.size_cast,p.weight_cast,p.size_cast,Uniform.d12,Uniform.d23,Uniform.d13]
    rw [root_term _ _ (norm_nonneg _),root_term _ _ (norm_nonneg _),
      root_term _ _ (norm_nonneg _),Real.sqrt_div (weight_pos p.real).le]
    unfold e Masses.energyOf
    rw [binding_eq,kappa]
    ring
  dsimp only at hr
  rw [hh] at hr
  exact hr

def energy (Q V : Triple n) := p.compareEnergy Q V 0 0

theorem energy_correct (V : Triple n) (h : regular Q = true) :
    let e := p.real.energyOf (embed Q) (embed V)
    (p.energy Q V = .lt ↔ e < 0) ∧ (p.energy Q V = .eq ↔ e = 0) ∧
    (p.energy Q V = .gt ↔ 0 < e) := by
  have double_neg (a : ℝ) : 2*a < 0 ↔ a < 0 := by constructor <;> intro h <;> linarith only [h]
  simpa [energy,double_neg] using p.compare_correct V 0 0 h

end ThreeBody.Exact.Parameters
