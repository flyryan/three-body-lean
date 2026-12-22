import PlanePathForce

/-! Every phase polynomial is continuous along this open six-coordinate branch. -/
namespace Three.PlanePath
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot}


lemma cPack {u v : Coord → V ℝ} (p : ContinuousAt u w) (q : ContinuousAt v w) :
    ContinuousAt (fun z => pack (u z) (v z)) w := by
  apply continuousAt_pi.mpr
  rintro (i|i)
  · exact continuousAt_pi.mp p i
  exact continuousAt_pi.mp q i

lemma cV (k : ready m h ℓ A w) :
    ContinuousAt (fun u => (flight m h ℓ A u).2.pair) w := by
  have p := cP k
  have q := cSecond k
  have b : ContinuousAt (fun u => m.m₂⁻¹ • (p₁ ℓ A u - p₂ m h ℓ A u)) w :=
    cScale continuousAt_const (p.sub q)
  have a : ContinuousAt (fun u => (-m.m₁⁻¹) • p₁ ℓ A u) w :=
    cScale continuousAt_const p
  have c : ContinuousAt (fun u => m.m₃⁻¹ • p₂ m h ℓ A u) w :=
    cScale continuousAt_const q
  exact cPack (b.sub a) (c.sub b)

lemma cRel (k : ready m h ℓ A w) :
    ContinuousAt (fun u => relative (flight m h ℓ A u)) w := by
  have z : (fun u => (flight m h ℓ A u).1.pair) = whereAt A :=
    funext fun _ => m.body_pair _
  have t : ContinuousAt (fun u => (flight m h ℓ A u).1.pair) w := by
    rw [z]; exact cPack (cX A w) (cY A w)
  exact t.prodMk (cV k)

def value (m : Data) (h : ℝ) (ℓ : V ℝ) (A : Axes n) (f : Phase) (w : Coord) :=
  observe (relative (flight m h ℓ A w)) f

theorem continuous (k : ready m h ℓ A w) (f : Phase) :
    ContinuousAt (value m h ℓ A f) w := by
  have t := (selected k).1.shell.1.1
  let u : Coord → State := fun z => relative (flight m h ℓ A z)
  have d : regular (u w) :=
    (flight m h ℓ A w).1.admissible.mpr t
  have j : ContinuousAt u w := cRel k
  exact (smooth_obs d f).continuousAt.comp j

end
end Three.PlanePath
