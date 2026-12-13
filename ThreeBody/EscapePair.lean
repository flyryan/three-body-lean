module

public import ThreeBody.EscapePairOsc

/-! # Physical regularized trajectories satisfy the full drift comparison -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape.Lift

open scoped RealInnerProductSpace

variable {L R A T δ t b : ℝ} {p q : Phase} {z w : ℝ → Phase}

theorem comparison_at (hL : 1 ≤ L) (ha : Pair.budget L ≤ A) :
    10000*L ≤ R → Envelope L R T z → Envelope L R T w →
    √(osc (z 0) (w 0)) ≤ A*δ → |innerEnergy (z 0)-innerEnergy (w 0)| ≤ A*δ →
    ‖speed (z 0)-speed (w 0)‖ ≤ A*δ → ‖outer (z 0)-outer (w 0)‖ ≤ A*δ →
    Drift A R δ T (fun t => osc (z t) (w t))
      (fun t => innerEnergy (z t)-innerEnergy (w t))
      (fun t => momentum (z t)-momentum (w t))
      (fun t => speed (z t)-speed (w t)) (fun t => outer (z t)-outer (w t)) := by
  intro hR P Q hF hh hv hy
  have joint := fun {t : ℝ} (ht : t ∈ Icc 0 T) => Pair.together hL hR P Q ht
  refine ⟨fun t ht => (joint ht).nonneg,hF,hh,hv,hy,?_⟩
  intro t ht
  have hu := joint ht
  exact ⟨_,_,_,_,_,Pair.osc_deriv P.run Q.run ht,(P.run.dh ht).sub (Q.run.dh ht),
    (Pair.momentum_rate P.run ht).sub (Pair.momentum_rate Q.run ht),
    (P.run.dv ht).sub (Q.run.dv ht),(P.run.dy ht).sub (Q.run.dy ht),
    hu.slope_target ha,hu.energy_target ha,hu.torque_target ha,
    hu.speed_target ha,hu.outer_target ha⟩

/-- The same constant works for every horizon. The two solutions use
the same regularized time. No lower bound on either base length is used. -/
theorem comparison (L : ℝ) (hL : 1 ≤ L) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ {A R δ T : ℝ} {z w : ℝ → Phase}, A₀ ≤ A →
    10000*L ≤ R → Envelope L R T z → Envelope L R T w →
    √(osc (z 0) (w 0)) ≤ A*δ → |innerEnergy (z 0)-innerEnergy (w 0)| ≤ A*δ →
    ‖speed (z 0)-speed (w 0)‖ ≤ A*δ → ‖outer (z 0)-outer (w 0)‖ ≤ A*δ →
    Drift A R δ T (fun t => osc (z t) (w t))
      (fun t => innerEnergy (z t)-innerEnergy (w t))
      (fun t => momentum (z t)-momentum (w t))
      (fun t => speed (z t)-speed (w t)) (fun t => outer (z t)-outer (w t)) := by
  exact ⟨Pair.budget L,Pair.budget_one hL,fun ha => comparison_at hL ha⟩

end ThreeBody.Release.Escape.Lift
