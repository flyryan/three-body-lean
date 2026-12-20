import OvalField

/-! Two active axes give a velocity basis fixed by a vertical derivation. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {Z : E → E}
  {q u v w : Idx → E} {t : Edge}


variable [CharZero E] {p : Bool → V E}

def rail (t : Edge) (p : Bool → V E) (j : Bool) := Stretch.slide t j (p j)

lemma read_rail (t : Edge) (p : Bool → V E) (i j) :
    Axial.axis t i (rail t p j)=if i=j then p i else 0 := by
  by_cases e : i=j
  · subst i
    simp only [↓reduceIte,rail,selfSlide]
  simp only [e,↓reduceIte,rail,otherSlide e]

lemma railFixed (t : Edge) (d : Law Z) (f : ∀ j, Z ∘ p j=0) (j) :
    Z ∘ rail t p j=0 := by
  apply determines t
  intro i
  rw [←Axial.diff d,read_rail]
  split
  · exact f _
  exact dif_zero d

lemma railIn (t : Edge) (p : Bool → V E) (j) : Along t p (rail t p j) := by
  intro i
  rw [read_rail]
  split
  · exact ⟨1,(one_smul _ _).symm⟩
  exact ⟨0,(zero_smul _ _).symm⟩

omit [CharZero E] in
lemma combine {a b : E} (h : Along t p u) (l : Along t p v) :
    Along t p (a • u+b • v) := by
  intro j
  obtain ⟨x,i⟩ := h j
  obtain ⟨y,k⟩ := l j
  exact ⟨a*x+b*y,by rw [Axial.add,Axial.scale,Axial.scale,i,k,smul_smul,smul_smul,add_smul]⟩

omit [CharZero E] in
lemma change {a : E} (d : Law Z) (f : Z ∘ u=0) (h : Z ∘ v=0) (l : Z a=0) :
    Z ∘ (u+a • v)=0 := by
  funext i
  change Z (u i+a*v i)=0
  rw [d.add,prodD d,l,show Z (u i)=0 from congrFun f i,show Z (v i)=0 from congrFun h i,
    zero_mul,mul_zero,zero_add,zero_add]

end
end Three.Oval
