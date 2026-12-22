import RayDifferentialFinal

/-! Three positive ordered gaps and their three corresponding travel times. -/
namespace Three.RayFrame
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H : Edge → ℝ}

def cols (x y z : ℝ) : Edge → ℝ
  | .x => x
  | .y => y
  | .z => z

def gaps (x y : ℝ) := cols x y (x+y)

def times (a b c s : ℝ) := cols (s+a) (s+b) (s+c)

def On (e : V ℝ) (D H : Edge → ℝ) (v q : Point) : Prop :=
  ∀ i, Site e (D i) (H i) v q i

lemma On.apart (k : On e D H v q) : Apart v :=
  fun i => ((k i).length.symm ▸ (k i).gap.ne')

lemma On.ahead (k : On e D H v q) : Ahead v q :=
  fun i => ((k i).long.symm ▸ (k i).ahead)

def entries (m : Data) (i j : Edge) := -coupling m i j

def weight (m : Data) (x y : ℝ) (j : Edge) := y*entries m .x j - x*entries m .y j

def pos (n : V ℝ) (b : Point) (j : Edge) := n ⋆₃ edgeAt b j

def difference (n : V ℝ) (x y : ℝ) : Observe :=
  y • look n .x - x • look n .y

lemma apply_difference (n : V ℝ) (x y : ℝ) (Y : Point) :
    difference n x y Y = y*(n ⋆₃ edgeAt Y .x) - x*(n ⋆₃ edgeAt Y .y) := rfl

lemma last (n : V ℝ) (b : Point) : pos n b .z=pos n b .x+pos n b .y := by
  simp only [pos,at_z,dot_add]

end
end Three.RayFrame
