import ExitEqualClockFinal

/-! Signed geometric data and the three kinds of linear coefficients. -/
namespace Three.ExitTable
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}


structure Diagram where
  pos : Edge → ℝ
  h : Edge → ℝ
  dot : Edge → Edge → ℝ
  area : Edge → Edge → ℝ
  wt : Edge → Edge → ℝ

structure Test (K : Type) where
  u : Edge → K
  x : Edge → K
  Z : Edge → Edge → K

def Diagram.heights (P : Diagram) (e : Edge) := P.h e ^2
def Diagram.step (P : Diagram) (e f : Edge) := P.pos f-P.pos e

def join (k : ℝ →+* K) (X Y : Test ℝ) (A B : K) : Test K where
  u e := A*k (X.u e)+B*k (Y.u e)
  x e := A*k (X.x e)+B*k (Y.x e)
  Z e f := A*k (X.Z e f)+B*k (Y.Z e f)

def Test.mix (X : Test K) (P : Diagram) (k : ℝ →+* K) (e f : Edge) :=
  X.Z e f / k (P.h e*P.h f)

def Diagram.entry (P : Diagram) (X : Test ℝ) (e f : Edge) :=
  MvPolynomial.C (P.wt e f)*form e f (P.h e) (P.h f) (P.dot e f) (P.area e f)
    (X.u e) (X.u f) (X.x e) (X.x f) (X.Z e f/(P.h e*P.h f))

def Diagram.read (P : Diagram) (X : Test ℝ) (l e f : Edge) :=
  (P.entry X l l+P.entry X e e+P.entry X f f)+
  (P.entry X e f+(P.entry X e l+P.entry X f l))

lemma Diagram.quiet (P : Diagram) (X : Test ℝ) (l e f : Edge) :
    ExitExtra.quiet (P.read X l e f) := by
  intro ε
  have t (i j : Edge) : pulse ε (P.entry X i j)=0 := by
    rw [entry,(rule ε).mul,pulse_C,silent _ _ _ _ _ _ _ _ _ _ _ ε]
    ring
  simp only [read,(rule ε).add,t,add_zero]

end
end Three.ExitTable
