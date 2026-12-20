import PoleChartOpen
import PoleChartVelocity

/-! Elementary vector expressions at inverse distance zero. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse


def Adapted (O : Set State) (v : Space → V ℝ) :=
  ∀ i, Ready O (fun w => v w i)

namespace Adapted
variable {O : Set State} {f g : Space → V ℝ} {s : Space → ℝ}

lemma scalar (a : Adapted O f) (b : Adapted O g) :
    Ready O (fun w => f w ⋆₃ g w) :=
  (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))

lemma norm (a : Adapted O f) (e : ∀ z ∈ O, f (0,z) ≠ 0) :
    Ready O (fun w => len (f w)) :=
  (a.scalar a).sqrt (fun z t => sq_positive (e z t))

lemma base {v : State → V ℝ} (t : AnalyticOnNhd ℝ v O) : Adapted O (fun w => v w.2) :=
  fun i => Ready.base (u:=fun z => v z i) (fun z h => coordinates (t z h) i)

lemma add (a : Adapted O f) (b : Adapted O g) : Adapted O (fun w => f w + g w) :=
  fun i => (a i).add (b i)

lemma sub (a : Adapted O f) (b : Adapted O g) : Adapted O (fun w => f w - g w) :=
  fun i => (a i).sub (b i)

lemma smul (a : Ready O s) (b : Adapted O f) : Adapted O (fun w => s w • f w) :=
  fun i => a.mul (b i)

lemma analytic (a : Adapted O f) {z : State} (k : z ∈ O) : AnalyticAt ℝ f (0,z) :=
  (analyticAt_pi_iff (Fm:=fun _ : Fin 3 => ℝ) (f:=fun i w => f w i)).mpr fun i =>
    (a i).analytic k

end Adapted

end
end Three.PoleChart
