import EndShiftRays

/-! Move a germ out along one physical half-orbit and back along the other. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

lemma tail_germ (d : σ≠0) {F : ℝ → ℝ}
    (g : ∀ᶠ t in atTop, F (σ*t)=0) :
    ∃ t, 0<t ∧ ∀ᶠ r in 𝓝 (σ*t), F r=0 := by
  obtain ⟨R,e⟩ := eventually_atTop.1 g
  obtain ⟨t,y⟩ := exists_gt (max R 0)
  refine ⟨t,(le_max_right _ _).trans_lt y,?_⟩
  have w : R < σ*t/σ := by rw [mul_div_cancel_left₀ _ d]; exact (le_max_left _ _).trans_lt y
  have r : ContinuousAt (fun a => a/σ) (σ*t) := continuousAt_id.div_const _
  filter_upwards [r.eventually (lt_mem_nhds w)] with u l
  simpa only [mul_div_cancel₀ _ d] using e (u/σ) l.le

theorem goes (d : σ≠0) (a : m.CartesianMotion I p v) (x : ray σ I)
    (a' : m.CartesianMotion J q w) (x' : ray σ J)
    (j : series σ b p v q w) (k : ∀ i, 0<c i) {P : Sampled.Poly n}
    (e : holds m c P (p 0,v 0)) : holds m c P (q 0,w 0) := by
  have g : ∀ᶠ t in atTop, watch p v 0 c (σ*t) P=0 :=
    (eventually_ge_atTop (0:ℝ)).mono (fun _ u =>
      (criterion a x.zero).mp e _ (x.times k u))
  obtain ⟨t,u,f⟩ := tail_germ (F:=fun r => watch q w 0 c r P) d ((j.test k P).goes g)
  exact from_germ a' x'.zero (x'.times k u.le) f

end
end Three.EndShift
