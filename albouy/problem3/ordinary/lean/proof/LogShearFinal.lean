import LogShearClock

/-! Every polynomial identity at finitely many positive clock rates survives the common offset. -/
namespace Three.LogShear
noncomputable section
open Filter Topology Asymptotics
variable {n : ℕ} {t u : ℝ} {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}


variable {ι α : Type} (F : ℝ → ℝ → ι → ℝ)

def coordinates (c : α → ℝ) (s t : ℝ) : α × ι → ℝ :=
  fun i => F s (c i.1 * t) i.2

theorem synchronized (a : ∀ i, represented (fun s t => F s (Real.exp t) i))
    (c : α → ℝ) (positive : ∀ j, 0<c j)
    (q : MvPolynomial (α × ι) ℝ)
    (e : ∀ᶠ t in atTop, MvPolynomial.eval (coordinates F c 0 t) q=0)
    (s : ℝ) : ∀ᶠ t in atTop, MvPolynomial.eval (coordinates F c s t) q=0 := by
  let x := fun u t => coordinates F c u (Real.exp t)
  have w : ∀ i : α × ι, represented (fun u t => x u t i) :=
    fun i => represented.clock (F:=fun s t => F s t i.2) (a i.2) (c i.1) (positive _)
  have y := polynomial x w q (Real.tendsto_exp_atTop.eventually e) s
  filter_upwards [Real.tendsto_log_atTop.eventually y,eventually_gt_atTop (0:ℝ)] with t b j
  simpa only [x,Real.exp_log j] using b

theorem identity (a : ∀ i, represented (fun s t => F s (Real.exp t) i))
    (q : MvPolynomial ι ℝ) (e : ∀ᶠ t in atTop, MvPolynomial.eval (F 0 t) q=0)
    (s : ℝ) : ∀ᶠ t in atTop, MvPolynomial.eval (F s t) q=0 := by
  have y := polynomial (fun u t => F u (Real.exp t)) a q (Real.tendsto_exp_atTop.eventually e) s
  filter_upwards [Real.tendsto_log_atTop.eventually y,eventually_gt_atTop (0:ℝ)] with t b j
  simpa only [Real.exp_log j] using b

end
end Three.LogShear
