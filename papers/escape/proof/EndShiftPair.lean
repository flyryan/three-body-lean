import ClocksFinal

/-! A pair of observations described by the same analytic expression at two offsets. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

def pair (b : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ → ℝ, represented (fun s t => F s (exp t)) ∧
    ∀ᶠ t in atTop, F 0 t=f t ∧ F b t=g t

theorem pair.goes (a : pair b f g) (e : ∀ᶠ t in atTop, f t=0) :
    ∀ᶠ t in atTop, g t=0 := by
  obtain ⟨F,r,j⟩ := a
  have d : ∀ᶠ t in atTop, F 0 (exp t)=0 :=
    tendsto_exp_atTop.eventually ((j.and e).mono fun _ k => k.1.1.trans k.2)
  have y := r.shift d b
  filter_upwards [tendsto_log_atTop.eventually y, j, eventually_gt_atTop (0:ℝ)] with t w p i
  rwa [exp_log i,p.2] at w

theorem pair.const (b a : ℝ) : pair b (fun _ => a) (fun _ => a) :=
  ⟨fun _ _ => a, represented.const _, Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩

theorem pair.time (b a : ℝ) : pair b (fun t => a*t) (fun t => a*t) := by
  refine ⟨fun _ t => a*t,⟨1,fun _ => a,analyticAt_const,fun _ => ?_⟩,
    Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩
  exact Eventually.of_forall fun t => by
    rw [pow_one,exp_neg,mul_left_comm,inv_mul_cancel₀ (exp_pos t).ne',mul_one]

end
end Three.EndShift
