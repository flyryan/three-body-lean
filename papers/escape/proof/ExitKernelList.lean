import ExitKernelBeta

/-! The coefficients of the four clock functions for the force primitive and its derivative. -/
namespace Three.ExitKernel
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


def short (v q : Point) (i : Edge) : VectorRead :=
  -((moment v i).smulRight (impact v i q)) - (radial v q i).smulRight (edgeAt v i)

def tall (v q : Point) (i : Edge) : VectorRead :=
  (radial v q i).smulRight (beta v q i) - (moment v i).smulRight (edgeAt v i)

lemma short_apply (v q : Point) (i : Edge) (Y : Point) :
    short v q i Y= -(center v Y i • impact v i q) - radial v q i Y • edgeAt v i := rfl

lemma tall_apply (v q : Point) (i : Edge) (Y : Point) :
    tall v q i Y= radial v q i Y • beta v q i - center v Y i • edgeAt v i := rfl

def table (m : Data) (v q : Point) (g : ℝ) : ListData where
  a := drive m v g
  b i := act m v g i (beta v q i)
  d i := (act m v g i).comp (bend v q i)
  e i := (act m v g i).comp (short v q i)
  f i := (act m v g i).comp (tall v q i)

lemma table_a (m : Data) (v q : Point) (g : ℝ) (i : Edge) :
    (table m v q g).a i=drive m v g i := rfl

lemma table_d (m : Data) (v q : Point) (g : ℝ) (i : Edge) (Y : Point) :
    (table m v q g).d i Y=act m v g i (bend v q i Y) := rfl

end
end Three.ExitKernel
