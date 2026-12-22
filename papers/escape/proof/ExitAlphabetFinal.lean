import ExitAlphabetTerm

/-! A zero first coefficient from any primitive over a finite clock extension. -/
namespace Three.ExitAlphabet
noncomputable section
open MvPolynomial ExitRate ExitLift ExitSeries LineValue ExitPulse
variable {E K : Type} [Field E] [Field K] {s : E} {D W : E → E} {k : ℝ →+* E}
  {P : LineValue.Point K E} {r : Edge → E} {a b ε : Edge → ℝ}


open LogPole LinePole LineTame LineBranch

lemma totals {ι : Type} {p : ι → E} {g h : ι → K}
    (v : ∀ j,Term P s (p j) (g j) (h j)) (t : Finset ι) :
    Term P s (∑ j ∈ t,p j) (∑ j ∈ t,g j) (∑ j ∈ t,h j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ExitSeries.zero P s
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (v a).add ih

theorem obstruction [CharZero K] [CharZero E] {ι : Type} [Fintype ι] {i : ℝ →+* K}
    (l : Law D) (d : D s=1) (m : ∀ z,D (P.i z)=0) (n : s≠0)
    (q : Data P (logD (reverseD D s) s⁻¹) s⁻¹) (u : Value P s⁻¹ 0)
    (r₀ : ∀ j,r j^2=normSq s (P.i (i (a j))) (P.i (i (b j))))
    (w : ∀ j,Value P (r j/s) (i (ε j))) (e : ∀ j,ε j^2=1)
    (p : ι → Expr) (c : ι → K) {x : E}
    (z : D x=∑ j,P.i (c j)*run (P.i.comp i) s r a (p j)) :
    (∑ j,c j*i (pulse ε (p j)))=0 := by
  have h:=totals (fun j=>(coefficient n u r₀ w e (p j)).scale (c j)) Finset.univ
  rw [←z] at h
  exact ExitSeries.obstruction l d m n q h

end
end Three.ExitAlphabet
