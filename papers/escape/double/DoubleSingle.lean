import DoubleRows

/-! A one-root difference of the intercept derivative is a multiple
of 1/r plus a derivative. The former cannot be integrated algebraically. -/
namespace Three.DoubleSingle
noncomputable section
open ExitLift ExitTable ExitTrace ExitAlphabet ExitWave DoubleProject DoubleClock
variable {E K R ι : Type} [Field E] [Field K] [Field R] [Algebra R E]
  [Fintype ι] {i : K →+* E} {k : ℝ →+* K} {D : E → E} {s : E}
  {r : Bool → Edge → E} {d : Bool} {e : Edge} {P : Diagram}

lemma flip (j : ℝ →+* E) (s : E) (u : Edge → E) (z : Edge → ℝ)
    (A : ListData) (M : Observe) (e : Edge) :
    run j s u z (first A M) - run j s (turn e u) z (first A M) =
    2*((u e)⁻¹*j (M (A.a e))-(s+j (z e))/u e*j (M (A.b e))) := by
  cases e <;> simp [ExitWave.first,tri,run_X,run_C,input,turn] <;> ring

lemma project (p : ExitGauge.Frame R i D s) (a : Switch R r d e) (k : ℝ →+* K)
    (z : Edge → ℝ) (A : ListData) (M : ι → Observe) (c : ι → K) :
    diff a.σ (∑ j,i (c j)*run (i.comp k) (i (k (rate d))*s) (r d) z (first A (M j))) =
    2*((r d e)⁻¹*i (∑ j,c j*k (M j (A.a e))) -
      (i (k (rate d))*s+i (k (z e)))/r d e*i (∑ j,c j*k (M j (A.b e)))) := by
  simp only [map_sum,scale p,map_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [diff,AddMonoidHom.coe_mk,ZeroHom.coe_mk,run_move p,a.here,flip,RingHom.comp_apply]
  ring

variable [CharZero E] [CharZero K] [FiniteDimensional R E] [IsAlgClosed K]

lemma obstruction (p : ExitGauge.Frame R i D s) {x : E} {a b u w : K}
    (q : x^2=ExitPulse.normSq s (i a) (i b)) (n : x≠0)
    (y : made D (2*(x⁻¹*i u-(s+i a)/x*i w))) : u=0 := by
  have t := ExitRate.radius p.law p.step (p.fix a) (p.fix b) q
  have h : made D ((s+i a)/x*i w) := by
    refine ⟨x*i w,?_⟩
    rw [prodD p.law,p.fix,mul_zero,add_zero,←t,mul_div_cancel_left₀ _ n]
  have two : D 2=0 := by simpa only [map_ofNat] using p.fix 2
  have m := (y.cancel p.law two two_ne_zero).add p.law h
  rw [sub_add_cancel] at m
  obtain ⟨l,g⟩ := m
  obtain ⟨j,d,B⟩ := p.base
  have z : ExitPulse.hit D s x (i (-u)) (i (-a*u)) l := by
    rw [ExitPulse.hit,g,prodD p.law,p.fix,LineResidue.inv p.law n,map_mul,map_neg,map_neg]
    field_simp
    linear_combination -i u*t
  exact neg_eq_zero.mp (ExitPulse.finite d B.finite p.law p.step p.fix q z)

theorem detect (p : ExitGauge.Frame R i D s) (q : dates (i.comp k) s r P)
    (a : Switch R r d e) (A : ListData) (M : ι → Observe) (c : ι → K)
    (v : made D (diff a.σ (∑ j,i (c j)*run (i.comp k) (i (k (rate d))*s)
      (r d) P.pos (first A (M j))))) : (∑ j,c j*k (M j (A.a e)))=0 := by
  rw [project p a] at v
  apply obstruction (rescale p k d) ((q d).square e) ((q d).live e)
    (w:=∑ j,c j*k (M j (A.b e)))
  simpa only [map_inv₀] using p.restore (inv_ne_zero ((map_ne_zero k).mpr (pos d).ne')) v

end
end Three.DoubleSingle
