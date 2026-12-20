import FastAnalyticSolve

/-! Every sampled polynomial is real analytic throughout its common ordinary time interval. -/
namespace Three.FastAnalytic
noncomputable section
open Filter Topology Set RealPhase TailKernel MvPolynomial
variable {σ : Type} [Fintype σ] {I : Set ℝ} {t s : ℝ}
variable {x : ℝ → σ → ℝ} {v : σ → MvPolynomial σ ℝ}


theorem polynomial (j : Runs v I x) (o : IsOpen I) (f : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℝ (fun t => eval (x t) f) I := by
  intro t a
  obtain ⟨y,b,e⟩ := solution j o a
  have u := ((ContinuousMap.evalCLM (M:=ℝ) ℝ (1:J)).analyticAt _).comp (form_at b f)
  have q : AnalyticAt ℝ (fun t' => t' - t) t := analyticAt_id.sub analyticAt_const
  have w : AnalyticAt ℝ (fun s => form f (y s) (1:J)) 0 := u
  apply (w.comp_of_eq q (sub_self t)).congr
  filter_upwards [q.continuousAt.tendsto.eventually (by rw [sub_self]; exact e),
    q.continuousAt.tendsto.eventually (by rw [sub_self]; exact small (o.mem_nhds a))] with r h k
  simp only [Function.comp_apply,← h,form_value,family_eq j k]
  simp

open Sampled
theorem trace {n : ℕ} {m : Data} {p q : ℝ → Triple}
    (h : m.CartesianMotion I p q) (s : ℝ) (c : Fin n → ℝ) (f : Sampled.Poly n) :
    AnalyticOnNhd ℝ (fun t => watch p q s c t f) (times I s c) := by
  let y := fun t => mark t (readings p q s c t)
  let u := fun i : Var n => D m c (X i)
  have j : Runs u (times I s c) y := by
    intro t b i
    have l := follows h s c t b (X i)
    simpa only [watch,point,eval_X] using l
  exact polynomial j (times_open h.op) f

end
end Three.FastAnalytic
