import ExitDetectLift

/-! Test joint algebraic independence of the entire list by only four signs. -/
namespace Three.ExitDetect
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitRate ExitAlphabet ExitLift ExitFour
variable {E : Type} [Field E] [CharZero E] {s x : E} {D : E → E}
  {a b : Edge → ℝ} {r : Edge → E} {k : ℝ →+* E}
  {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr} {z : ι → E}


theorem separate (clock : Clock k D s)
    (q : Roots k s r a b) (o : isolated l a) (u : same a b r)
    (rank : spans l p) (f : ∀ e,D (z e)=run k s r a (p e)) :
    ExitRows.separates D s z := by
  intro c h x
  refine detects clock q o u rank c h ?_ x
  rw [ExitRows.total clock.law]
  simp only [prodD clock.law,h,zero_mul,zero_add,f]

theorem injective (clock : Clock k D s)
    (q : Roots k s r a b) (o : isolated l a) (u : same a b r)
    (rank : spans l p) (f : ∀ e,D (z e)=run k s r a (p e)) :
    Function.Injective (ExitPrimitive.read k s z) := by
  apply ExitPrimitive.injective clock _ (separate clock q o u rank f)
  intro e
  rw [f]
  exact run_fixed clock q _

end
end Three.ExitDetect
