import FlightLevelFinal

/-! A quadratic test for the direction of angular momentum. -/
namespace Three.FlightAngle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier FlightSpin FlightLevel
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

def delta (v y : Point) :=
  edgeAt y .x ×₃ edgeAt v .y + edgeAt v .x ×₃ edgeAt y .y

def linear (l : V ℝ) (v : Point) : Point →ₗ[ℝ] ℝ where
  toFun y := l ⋆₃ delta v y
  map_add' x y := by
    simp only [delta,PathForce.edge_add,sum_cross,cross_sum,dot_add]
    ring
  map_smul' a y := by
    simp only [delta,PathForce.edge_smul,scaled_cross,cross_scaled,dot_add,dot_mul,
      RingHom.id_apply,smul_eq_mul]
    ring

lemma smooth (l : V ℝ) (x : Point) :
    AnalyticAt ℝ (fun y => l ⋆₃ pole y) x := by
  have a : AnalyticAt ℝ (fun y : Point => y) x := analyticAt_id
  have p (j : Fin 3) : AnalyticAt ℝ (fun y => edgeAt y .x j) x := by
    simp only [at_x]; exact PathForce.coord a _
  have q (j : Fin 3) : AnalyticAt ℝ (fun y => edgeAt y .y j) x := by
    simp only [at_y]; exact PathForce.coord a _
  have k (i j : Fin 3) : AnalyticAt ℝ
      (fun y => edgeAt y .x i*edgeAt y .y j-edgeAt y .x j*edgeAt y .y i) x :=
    ((p i).mul (q j)).sub ((p j).mul (q i))
  exact ((analyticAt_const.mul (k 1 2)).add
    (analyticAt_const.mul (k 2 0))).add (analyticAt_const.mul (k 0 1))

def test (l : V ℝ) (v : Point) : MixedRead.Test v where
  value y := l ⋆₃ pole y
  linear := linear l v
  smooth := smooth l
  shift t y := by
    change _ = _ + t*(l ⋆₃ delta v y) + _
    simp only [pole,delta,PathForce.edge_add,PathForce.edge_smul,cross_sum,sum_cross,
      scaled_cross,cross_scaled,dot_add,dot_mul]
    ring
end
end Three.FlightAngle
