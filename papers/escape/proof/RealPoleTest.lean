import StraightRowsFinal

/-! A local residue statement for a function on a late real ray. -/
namespace Three.RealPole
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


abbrev Ambient := AlgebraicClosure ExitGerm.E
def out : ExitGerm.E →+* Ambient := algebraMap _ _

/-- The finite subfield of the ambient field is allowed to depend on the primitive. -/
structure Chart (h : ℝ) (K E : Type) [Field K] [Field E] [CharZero K] [CharZero E] where
  pt : LineValue.Point K E
  d : E → E
  clock : E
  real : ℝ →+* K
  into : E →+* Ambient
  law : Law d
  step : d clock = 1
  fixed : ∀ c,d (pt.i c)=0
  lifting : ∀ c,into (pt.i (real c))=out (ExitGerm.k c)
  time : into clock=out ExitGerm.time
  localData : Data pt (logD d (clock+pt.i (real h))) (clock+pt.i (real h))

def Chart.shift (B : Chart h K E) (a : ℝ) := B.clock+B.pt.i (B.real a)

def Test (h : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E] (B : Chart h K E),
    ∃ x, B.into x = out (ExitGerm.put f) ∧
      Reads B.pt B.d (B.shift h) x (B.real a)

lemma Test.congr (l : Test h f a) (e : ∀ᶠ s in atTop, f s=g s) : Test h g a := by
  intro K E _ _ _ _ B
  rw [←ExitGerm.equals e]
  exact l B

end
end Three.RealPole
