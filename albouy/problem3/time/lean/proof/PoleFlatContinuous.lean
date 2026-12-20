import PoleFlatRead

/-! Regularity of the local six-coordinate section. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}
namespace Pair
variable (a : Pair l) (p : Site)


variable {b : Six}

lemma vectorA (i j : Fin 6) (b : Six) :
    AnalyticAt ℝ (fun c : Six => a.add (c i) (c j)) b := by
  exact (((ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).analyticAt b).smul analyticAt_const).add
    (((ContinuousLinearMap.proj j : Six →L[ℝ] ℝ).analyticAt b).smul analyticAt_const)

lemma baseA (b : Six) : AnalyticAt ℝ a.base b :=
  (a.vectorA 0 1 b).prod ((a.vectorA 2 3 b).prod analyticAt_const)

lemma spinA (b : Six) : AnalyticAt ℝ (a.spin p) b :=
  (p.CA (a.base b)).comp (a.baseA b)

lemma decodeA (n : a.spin p b ≠ 0) : AnalyticAt ℝ (a.decode p) b := by
  have c := a.spinA p b
  have d := (scalar c c).inv (sq_positive n).ne'
  exact (a.vectorA 0 1 b).prod ((a.vectorA 2 3 b).prod
    (d.smul (vector (a.vectorA 4 5 b) c)))

end Pair

end
end Three.PoleFlat
