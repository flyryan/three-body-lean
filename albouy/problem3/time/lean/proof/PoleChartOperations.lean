import PoleEllipseCycle
import Measurements

/-! Analytic vector operations on the coordinate domain. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : E} {f g : E → V ℝ}

theorem coordinates (p : AnalyticAt ℝ f z) (i : Fin 3) : AnalyticAt ℝ (fun y => f y i) z :=
  (analyticAt_pi_iff (Fm := fun _ : Fin 3 => ℝ) (f:= fun i y => f y i)).mp p i

theorem scalar (p : AnalyticAt ℝ f z) (q : AnalyticAt ℝ g z) :
    AnalyticAt ℝ (fun y => f y ⋆₃ g y) z :=
  (((coordinates p 0).mul (coordinates q 0)).add
    ((coordinates p 1).mul (coordinates q 1))).add ((coordinates p 2).mul (coordinates q 2))

theorem vector (p : AnalyticAt ℝ f z) (q : AnalyticAt ℝ g z) :
    AnalyticAt ℝ (fun y => f y ×₃ g y) z := by
  have e (i j) := ((coordinates p i).mul (coordinates q j)).sub
    ((coordinates p j).mul (coordinates q i))
  exact (analyticAt_pi_iff (Fm:=fun _ : Fin 3 => ℝ)
    (f:=fun i y => (f y ×₃ g y) i)).mpr fun i => by
      fin_cases i
      · exact e 1 2
      · exact e 2 0
      · exact e 0 1

theorem norm (p : AnalyticAt ℝ f z) (q : f z ≠ 0) :
    AnalyticAt ℝ (fun y => len (f y)) z := root (scalar p p) (sq_positive q)

theorem xA (z : State) : AnalyticAt ℝ (fun u : State => u.1) z :=
  (ContinuousLinearMap.fst ℝ (V ℝ) (V ℝ × V ℝ)).analyticAt z

theorem vA (z : State) : AnalyticAt ℝ (fun u : State => u.2.1) z :=
  ((ContinuousLinearMap.fst ℝ (V ℝ) (V ℝ)).analyticAt z.2).comp
    ((ContinuousLinearMap.snd ℝ (V ℝ) (V ℝ × V ℝ)).analyticAt z)

theorem NA (z : State) : AnalyticAt ℝ (fun u : State => u.2.2) z :=
  ((ContinuousLinearMap.snd ℝ (V ℝ) (V ℝ)).analyticAt z.2).comp
    ((ContinuousLinearMap.snd ℝ (V ℝ) (V ℝ × V ℝ)).analyticAt z)

end
end Three.PoleChart
