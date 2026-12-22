import ExitFamilyTerminal

/-! Write both position and velocity as a free part plus an exact first correction. -/
namespace Three.ExitFamily
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {R : ℝ→Point}


def family (h : Params → Track) (g : ℝ) (v b q : Point) (t : ℝ) :=
  h (inputs g v b q t)

def X (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  pos m (g*t) v (q+t • b) (family h g v b q t) (s-4)

def Y (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  vel m (g*t) v (family h g v b q t) (s-4)

def W (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  ExitFlight.rate m g v (family h g v b q t) s

def Z (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  ExitFlight.change m g v b (family h g v b q t) s

lemma X_eq : X m g v b q h t s=ExitLine.line s v q+t • Z m g v b q h t s :=
  ExitFlight.factor _ _ _ _ _ _ _ _

lemma Y_eq : Y m g v b q h t s=v+t • W m g v b q h t s :=
  ExitFamily.factor _ _ _ _ _ _

lemma X_zero : X m g v b q h 0 s=ExitLine.line s v q := by
  rw [X_eq,zero_smul,add_zero]

lemma start (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    family h g v b q 0=TailChart.drive m 0 v q := by
  rw [family,at_zero,c.initial]

lemma first_rate (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, W m g v b (offset m v δ) h 0 s=
      ExitImpulse.U m v g (X m g v b (offset m v δ) h 0 s) := by
  filter_upwards [initial p d m g] with s a
  rw [W,start c,X_zero,a]

end
end Three.ExitFamily
