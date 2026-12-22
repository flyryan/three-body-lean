import ExitInputApply

/-! A single polynomial identity in the original positions yields the entire sector. -/
namespace Three.ExitInput
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight ExitLog
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


def holds (m : Data) (g : ℝ) (v b : Point) (H : Track) (f : MvPolynomial Edge ℝ) :=
  ∀ᶠ T in atTop,MvPolynomial.eval (ImpulseSieve.speed (pos m g v b H T)) f=0

lemma shift : Tendsto (fun t:ℝ=>t-4) atTop atTop := by
  simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-4:ℝ) tendsto_id

theorem law (e : TailChart.Branch m v 0 h) (n : g≠0) (p : Sol m g v b H)
    (l : holds m g v b H f) : sector m g v b h f := by
  apply open_up e
  have r := shift.comp Real.tendsto_exp_atTop
  have a := (spot_limit.comp r).eventually (p.agree e)
  filter_upwards [r.eventually l,a,Real.tendsto_exp_atTop.eventually (eventually_gt_atTop 4)]
    with t y j u
  have b₀ : offset m v 0+(1:ℝ) • b=b := by simp [offset]
  have x:=read (t:=1) (δ:=0) (m:=m) (v:=v) (b:=b) (h:=h) (H:=H) n u
    (by rw [b₀,mul_one];exact p) (by rw [b₀,mul_one];exact j)
  rw [b₀,mul_one,ordinary] at x
  have g' : (LogShear.sample t 0).1 = Real.exp (-t) := by
    simp [LogShear.sample,LogShear.slope,Prod.smul_mk]
  rw [g'] at x
  rw [←x]
  have h₁ (q : Point) : ExitVariation.scaled 1 q = ImpulseSieve.speed q := by
    funext i
    simp [ExitVariation.scaled]
  rw [h₁]
  exact y

end
end Three.ExitInput
