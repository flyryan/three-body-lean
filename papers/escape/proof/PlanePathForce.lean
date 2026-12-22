import PlanePathKinetic

/-! The chosen positive radial branch varies continuously with all six readings. -/
namespace Three.PlanePath
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot}


def whereAt (A : Axes n) (u : Coord) := pack (firstEdge A u) (secondEdge A u)

lemma first_at (A : Axes n) (u : Coord) : edgeAt (whereAt A u) .x = firstEdge A u :=
  funext fun i => at_x _ i
lemma second_at (A : Axes n) (u : Coord) : edgeAt (whereAt A u) .y = secondEdge A u :=
  funext fun i => at_y _ i

lemma length (A : Axes n) (w : Coord) (e : Edge) :
    ContinuousAt (fun u => RealPhase.dist (whereAt A u) e) w := by
  have c : ContinuousAt (fun u => edgeAt (whereAt A u) e) w := by
    cases e
    · simp only [first_at];exact cX A w
    · simp only [second_at];exact cY A w
    simp only [at_z,first_at,second_at]
    exact (cX A w).add (cY A w)
  exact (cDot c c).sqrt

lemma away (k : ready m h ℓ A w) : Apart (whereAt A w) := by
  have a := (selected k).1.shell.1.1
  change (m.body (whereAt A w)).apart at a
  have d := (m.body (whereAt A w)).admissible.mpr a
  rwa [m.body_pair] at d

lemma cU (k : ready m h ℓ A w) :
    ContinuousAt (fun u => m.potential (m.body (whereAt A u))) w := by
  simp only [Data.potential,←Triple.dist_x,←Triple.dist_y,←Triple.dist_z,m.body_pair]
  have c (t : ℝ) (e : Edge) :
      ContinuousAt (fun u => t / RealPhase.dist (whereAt A u) e) w :=
    continuousAt_const.div (length A w e) (away k e)
  exact ((c _ .x).add (c _ .y)).add (c _ .z)

lemma cOffset (m : Data) {p q y : Coord → V ℝ} {t : Coord → ℝ}
    (u : ContinuousAt p w) (v : ContinuousAt q w) (k : ContinuousAt y w)
    (j : ContinuousAt t w) (e : y w ≠ 0) :
    ContinuousAt (fun z => offset m (p z) (q z) (y z) (t z)) w := by
  have z : ContinuousAt (fun i => m.secondV (p i) (q i)) w :=
    (cScale (continuousAt_const (y:=m.m₂⁻¹+m.m₃⁻¹)) v).sub
      (cScale (continuousAt_const (y:=m.m₂⁻¹)) u)
  have a := (continuousAt_const (y:=m.m₂⁻¹+m.m₃⁻¹)).mul (cDot k k)
  have h := mul_pos (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)) (norm_positive e)
  have b := cDot z k
  have g := j.sub (cCost m u v)
  have s := ((b.pow 2).add (((continuousAt_const (y:=(2:ℝ))).mul a).mul g)).sqrt
  exact (s.sub b).div a h.ne'

lemma cSecond (k : ready m h ℓ A w) : ContinuousAt (p₂ m h ℓ A) w := by
  have v := cY A w
  have q := cQ k
  have t := (continuousAt_const (y:=h)).add (cU k)
  have o := cOffset m (cP k) q v t (Accept.ny k)
  exact q.add (cScale o v)

end
end Three.PlanePath
