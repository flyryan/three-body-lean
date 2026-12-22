import OpenTestFinal

/-! Two successive polynomial evaluations commute with every field embedding. -/
namespace Three.OpenEmbed
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


def atPair {B : Type} [CommRing B] (u : ℝ →+* B) (z y : B) :=
  eval₂RingHom (eval₂RingHom u z) y

lemma after_eval {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (e : B →+* C) (u : A →+* B) (s : B) :
    e.comp (eval₂RingHom u s) = eval₂RingHom (e.comp u) (e s) := by
  ext a
  · change e ((Polynomial.C a).eval₂ u s) = (Polynomial.C a).eval₂ _ _
    rw [eval₂_C,eval₂_C]; rfl
  · change e (X.eval₂ u s) = X.eval₂ _ _
    rw [eval₂_X,eval₂_X]

lemma track {B C : Type} [CommRing B] [CommRing C] (e : B →+* C)
    (u : ℝ →+* B) (s x : B) :
    e.comp (atPair u s x) = atPair (e.comp u) (e s) (e x) := by
  rw [atPair,atPair,after_eval,after_eval]

def Rel (i : ℝ →+* E) (s x : E) :=
  ∃ f : Polynomial (Polynomial ℝ), f≠0 ∧ atPair i s x f = 0

omit [CharZero E] in
lemma Rel.map {F : Type} [Field F] {u : ℝ →+* E}
    (h : Rel u s x) (e : E →+* F) : Rel (e.comp u) (e s) (e x) := by
  obtain ⟨f,n,v⟩ := h
  exact ⟨f,n,by rw [←track,RingHom.comp_apply,v,map_zero]⟩

end
end Three.OpenEmbed
