import OpenEmbedFinal

/-! A repeated auxiliary entry reuses the two independent square roots. -/
namespace Three.OpenMasks
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


def dup {B : Type} (v : Edge → B) (e : Edge) := if e=.x then v .x else v .y

def signs (g h : ℝ) (e : Edge) := if e=.z then 1 else masks .x g h e

def vanishes (p : Expr) : Prop :=
  ∀ g h : ℝ,g^2=1 → h^2=1 → pulse (signs g h) p=0

lemma signs_sq {g h : ℝ} (u : g^2=1) (v : h^2=1) (e : Edge) :
    signs g h e ^ 2 = 1 := by
  by_cases l : e=.z
  · simp [signs,l]
  simpa [signs,l] using masks_sq .x u v e

lemma isolate (n : a .x ≠ a .y) : isolated .x (dup a) := by
  intro e h
  simp [dup,h,n]

omit [CharZero E] [Field E] in
lemma agree (n : a .x ≠ a .y) : same (dup a) (dup b) (dup r) := by
  intro e f d _
  cases e <;> cases f <;> first | rfl | exact (n d).elim | exact (n d.symm).elim

omit [CharZero E] in
lemma double {u : ℝ →+* E} (q : ∀ e : Edge,e≠.z →
    r e≠0 ∧ r e ^ 2=normSq s (u (a e)) (u (b e)) ∧ 0<b e) :
    Roots u s (dup r) (dup a) (dup b) := by
  have l := q .x (by decide)
  have h := q .y (by decide)
  constructor
  · intro e; unfold dup; split
    · exact l.1
    · exact h.1
  · intro e; unfold dup; split
    · exact l.2.1
    · exact h.2.1
  intro e; unfold dup; split
  · exact l.2.2
  · exact h.2.2

end
end Three.OpenMasks
