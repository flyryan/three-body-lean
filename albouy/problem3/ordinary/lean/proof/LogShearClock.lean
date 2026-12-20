import LogShearProducts

/-! Clock dilation adds a constant to logarithmic time and commutes with the common offset. -/
namespace Three.LogShear
noncomputable section
open Filter Topology Asymptotics
variable {n : ℕ} {t u : ℝ} {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}


open Real

def clock (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (exp (-c)*x.1,exp (-c)*(x.2+c*x.1))

lemma linear_clock (c : ℝ) : AnalyticAt ℝ (clock c) 0 := by
  have a : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) 0 := analyticAt_fst
  have b : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) 0 := analyticAt_snd
  exact (analyticAt_const.mul a).prod (analyticAt_const.mul (b.add (analyticAt_const.mul a)))

lemma clock_sample (t c s : ℝ) : clock c (sample t s)=sample (t+c) s := by
  ext <;> simp [clock,sample,slope,exp_add]
  ring

lemma represented.clock_add {F : ℝ → ℝ → ℝ} (a : represented F) (c : ℝ) :
    represented (fun s t => F s (t+c)) := by
  obtain ⟨n,f,d,k⟩ := a
  have b : AnalyticAt ℝ f (clock c 0) := by rw [show clock c 0=0 by ext <;> simp [clock]]; exact d
  refine ⟨n,fun x => exp c ^ n * f (clock c x),
    analyticAt_const.mul (b.comp (linear_clock c)), fun s => ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop c tendsto_id).eventually (k s)] with t w
  simp only [id_eq] at w
  rw [clock_sample,w,←mul_assoc,←mul_pow,←exp_add,show c + -(t+c) = -t by ring]

lemma represented.clock {F : ℝ → ℝ → ℝ} (a : represented (fun s t => F s (exp t)))
    (c : ℝ) (hc : 0<c) :
    represented (fun s t => F s (c*exp t)) := by
  simpa only [exp_add,exp_log hc,mul_comm c] using a.clock_add (log c)

end
end Three.LogShear
