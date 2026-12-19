import StretchShift

/-! Four independent linear conditions for positions on two fixed axes. The directions need not be distinct. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial
variable {w : Bool → V ℝ}

lemma cutRow {P : Ideal R} (p : P.IsPrime) (v : V ℝ) (n : v≠0)
    (l : ∀ i a, axisLin t j v i a∈P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q.height+2≤P.height ∧
      ∀ b, b≠j → ∀ u i a, axisLin t b u i a∈P → axisLin t b u i a∈Q := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp n
  have o := realOut (C : ℝ →+* R) p (show v i≠0 from h)
  obtain ⟨a,b,x,y,k⟩ := indices i
  have f (a) (x : a≠i) : shift t j a (axisLin t j v i a)∉P := by
    rw [effect,selfSlide]
    simpa [unit,x] using o
  have g : shift t j a (axisLin t j v i b)=0 := by
    rw [effect,selfSlide]
    simp [unit,x,k]
  obtain ⟨Q,q,_,e,r⟩ := removePair C p (shiftLaw t j a) (shiftLaw t j b)
    (l i a) (l i b) (f a x) g (f b y)
  refine ⟨Q,q,e,?_⟩
  intro l k u i c z
  exact r _ z (by rw [effect,otherSlide k];simp) (by rw [effect,otherSlide k];simp)

theorem lower (p : (positionEquations S).IsPrime) (n : ∀ j, w j≠0)
    (b : pinned t w S) : 4≤(positionEquations S).height := by
  obtain ⟨Q,q,e,u⟩ := cutRow p _ (n true) (b.rows true)
  obtain ⟨P,_,l,_⟩ := cutRow q _ (n false) (t:=t) (j:=false)
    (fun i a => u false (by decide) _ _ _ (b.rows _ i a))
  have a : 2≤Q.height := (le_add_self).trans l
  rw [show (4:ℕ∞)=2+2 by norm_num]
  exact (add_le_add_left a _).trans e

end
end Three.Stretch
