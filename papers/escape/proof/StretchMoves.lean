import StretchEigen

/-! Choose one derivation for each of the two axial changes. They need only have the required values on positions. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {E : Type} [Field E] {c : ℝ →+* E} {D F : E → E} {q u v : Idx → E}
  {t : Edge}


def Moves (c : ℝ →+* E) (t : Edge) (q : Idx → E) :=
  ∀ z, Along t (fun j => Axial.axis t j q) z →
    ∃ D, Delta c D ∧ D ∘ q=z

def Split (t : Edge) (q : Idx → E) (D F : E → E) :=
  D ∘ B t q=B t q ∧ D ∘ Axial.H t q=0 ∧
  F ∘ B t q=0 ∧ F ∘ Axial.H t q=Axial.H t q

lemma Moves.split [CharZero E] (w : Moves c t q) :
    ∃ D F : E → E, Delta c D ∧ Delta c F ∧ Split t q D F := by
  have a := base_alt t (B t q) 0
  have b := base_alt t 0 (Axial.H t q)
  obtain ⟨D,d,u⟩ := w (arrange t (B t q) 0) (by
    rintro (_|_)
    · exact ⟨1,a.1.trans (one_smul _ _).symm⟩
    exact ⟨0,a.2.trans (zero_smul _ _).symm⟩)
  obtain ⟨F,f,v⟩ := w (arrange t 0 (Axial.H t q)) (by
    rintro (_|_)
    · exact ⟨0,b.1.trans (zero_smul _ _).symm⟩
    exact ⟨1,b.2.trans (one_smul _ _).symm⟩)
  refine ⟨D,F,d,f,?_⟩
  have l (j) := (diff d.law t j q).trans (congrArg (Axial.axis t j) u)
  have k (j) := (diff f.law t j q).trans (congrArg (Axial.axis t j) v)
  exact ⟨(l false).trans a.1,(l true).trans a.2,(k false).trans b.1,(k true).trans b.2⟩

lemma unique [CharZero E] (b : B t u=B t v) (h : Axial.H t u=Axial.H t v) : u=v := by
  apply sub_eq_zero.mp
  apply determines t
  intro i
  rw [Axial.sub]
  cases i
  · exact sub_eq_zero.mpr b
  exact sub_eq_zero.mpr h

lemma diffB (d : Law D) (t) (q : Idx → E) : D ∘ B t q=B t (D ∘ q) := diff d t false q
lemma diffH (d : Law D) (t) (q : Idx → E) : D ∘ Axial.H t q=Axial.H t (D ∘ q) := diff d t true q

lemma Split.twice [CharZero E] (a : Split t q D F) (d : Law D) :
    D ∘ D ∘ q=D ∘ q := by
  apply unique (t:=t)
  · rw [←diffB d,←diffB d,a.1,a.1]
  rw [←diffH d,←diffH d,a.2.1,dif_zero d]

end
end Three.Stretch
