import ExitVerifyClock

/-! A sufficient condition for independence along the actual free line. -/
namespace Three.ExitVerify
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitLift ExitAlphabet ExitPulse ExitRate ExitFour
variable {ι : Type} [Fintype ι] {p : ι → Expr} {l : Edge} {a b : Edge→ℝ}

open Filter Topology ExitGerm ExitPrimitive ExitAlong
variable {r : ℝ → Edge → ℝ} {z : ℝ → ι → ℝ}

theorem detect (q : Roots k time (ExitRead.image r) a b)
    (u : same a b (ExitRead.image r)) (rank : certificate a b p)
    (v : rates r a p z) : free z := by
  obtain ⟨D,c,h⟩:=ExitGerm.extend
  have g (i) : D (vector z i)=run k time (ExitRead.image r) a (p i) := by
    rw [vector,h (v i),reading]
  have m:=injective c q u rank g
  intro f y
  apply m
  rw [map_zero,test]
  exact equals (g:=0) y

open RealPhase ExitLine ExitPlane
variable {m : Data} {v : Point} {δ : ℝ}

theorem scalene (h : Scalene v) (m : Data) (d : δ≠0)
    (rank : certificate (center v (offset m v δ)) (liftSq v (offset m v δ)) p)
    (g : rates (radius v (offset m v δ)) (center v (offset m v δ)) p z) :
    free z :=
  detect (ExitRead.roots h m d) (consistent h _) rank g

end
end Three.ExitVerify
