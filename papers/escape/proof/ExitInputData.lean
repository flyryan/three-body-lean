import ExitLogFinal

/-! Normalize an arbitrary offset and scale in the same outgoing chart. -/
namespace Three.ExitInput
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight ExitLog
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


def address (g δ s t : ℝ) : ℝ×ℝ := (t/s,(t*Real.log s-δ/g)/s)

lemma clk (e : 4<s) : clock (s-4)^2 = 1/s := by
  have k:=clock_eq (T:=s-4) (by linarith)
  rw [sub_add_cancel] at k
  exact (eq_div_iff (by linarith : s≠0)).mpr (by rw [mul_comm,k])

lemma data_eq (m : Data) (v b : Point) (n : g≠0) (e : 4<s) (δ t : ℝ) :
    anchor m g v b (address g δ s t) =
      data m (g*t) v (offset m v δ+t • b) (spot (s-4)) := by
  have r:=TailPair.log_clock (T:=s-4) (by linarith)
  rw [sub_add_cancel] at r
  rw [anchor,data,translate,spot_value (by linarith : -3<s-4),clk e]
  congr 1
  · simp only [address]
    ring
  · congr 1
    funext i
    simp only [address,offset,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    rw [show Real.log (clock (s-4))= -Real.log s/2 by linarith]
    field_simp
    ring

lemma ordinary (g t : ℝ) :
    address g 0 (Real.exp t) 1=LogShear.sample t 0 := by
  simp [address,LogShear.sample,LogShear.slope,Prod.smul_mk,Real.exp_neg,div_eq_mul_inv,mul_comm]

end
end Three.ExitInput
