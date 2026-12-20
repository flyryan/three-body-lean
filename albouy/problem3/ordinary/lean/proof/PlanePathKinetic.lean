import PlanePathChoice

/-! Continuity of both solved momenta before the final radial adjustment. -/
namespace Three.PlanePath
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot}


def p₁ (ℓ : V ℝ) (A : Axes n) (u : Coord) := one ℓ (firstEdge A u) (secondEdge A u) (u 4) (u 5)
def q₀ (ℓ : V ℝ) (A : Axes n) (u : Coord) := two ℓ (firstEdge A u) (secondEdge A u) (p₁ ℓ A u)
def p₂ (m : Data) (h : ℝ) (ℓ : V ℝ) (A : Axes n) (u : Coord) :=
  second m h ℓ (firstEdge A u) (secondEdge A u) (u 4) (u 5)
def flight (m : Data) (h : ℝ) (ℓ : V ℝ) (A : Axes n) (u : Coord) :=
  state m h ℓ (firstEdge A u) (secondEdge A u) (u 4) (u 5)

theorem lifted (a : compatible n ℓ) (k : ready m h ℓ A w) :
    lift m h ℓ A w (flight m h ℓ A w) ∧
      0 < observe (relative (flight m h ℓ A w)) radialY :=
  ⟨raised a (selected k).1,(selected k).2⟩

lemma cX (A : Axes n) (w : Coord) : ContinuousAt (firstEdge A) w := lin_cont A w 0 1
lemma cY (A : Axes n) (w : Coord) : ContinuousAt (secondEdge A) w := lin_cont A w 2 3

lemma near (k : ready m h ℓ A w) : ∀ᶠ u in 𝓝 w, ready m h ℓ A u :=
  nearby (cX A w) (cY A w) (continuous_apply 4).continuousAt (continuous_apply 5).continuousAt k

lemma cP (k : ready m h ℓ A w) : ContinuousAt (p₁ ℓ A) w := by
  have u := cX A w
  have v := cY A w
  have c : ContinuousAt (fun _ : Coord => ℓ) w := continuousAt_const
  have r : ContinuousAt (fun u : Coord => u 4) w := (continuous_apply 4).continuousAt
  have s : ContinuousAt (fun u : Coord => u 5) w := (continuous_apply 5).continuousAt
  have x := cDot u u
  have y := cDot v v
  have e := cDot u v
  have d : ContinuousAt (fun t => det2 (firstEdge A t) (secondEdge A t)) w :=
    (x.mul y).sub (e.pow 2)
  exact cScale (d.inv₀ (Accept.area k)) (((cScale ((r.mul y).sub (s.mul e)) u).add
       (cScale ((s.mul x).sub (r.mul e)) v)).sub (cScale (cDot c v) (cCross u v)))

lemma cQ (k : ready m h ℓ A w) : ContinuousAt (q₀ ℓ A) w := by
  have v := cY A w
  have c : ContinuousAt (fun _ : Coord => ℓ) w := continuousAt_const
  exact cScale ((cDot v v).inv₀ (norm_positive (Accept.ny k)).ne')
    (cCross (c.sub (cCross (cX A w) (cP k))) v)

end
end Three.PlanePath
