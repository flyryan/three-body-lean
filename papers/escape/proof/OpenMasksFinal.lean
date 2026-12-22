import OpenMasksPair

/-! Put the radial entry back as a linear polynomial before evaluating the expression. -/
namespace Three.OpenMasks
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


def radial (b : Edge → ℝ) (e : Edge) := if e=.z then 0 else b e

def liftR (u : ℝ →+* E) (s : E) (r : Edge → E) (a : Edge → ℝ) (e : Edge) :=
  if e=.z then s+u (a .z) else r e

omit [CharZero E] in
lemma squares {u : ℝ →+* E} (q : Roots u s r (dup a) (dup b)) (e : Edge) :
    liftR u s r a e ^ 2 = normSq s (u (a e)) (u (radial b e)) := by
  cases e
  · exact q.square .x
  · exact q.square .y
  · simp [liftR,radial,normSq]

omit [CharZero E] in
lemma passR {F : Type} [Field F] (j : E →+* F) {u : ℝ →+* E} {w : ℝ →+* F}
    {t : F} {y : Edge → F} (h : j.comp u=w) (d : j s=t) (c : j ∘ r=y)
    (a : Edge → ℝ) (p : Expr) :
    j (run u s (liftR u s r a) a p) = run w t (liftR w t y a) a p := by
  subst w t y
  have z : j ∘ liftR u s r a = liftR (j.comp u) (j s) (j ∘ r) a := by
    funext e
    simp only [Function.comp_apply,liftR,RingHom.comp_apply]
    split
    · exact map_add j _ _
    · rfl
  rw [transport,z]

end
end Three.OpenMasks
