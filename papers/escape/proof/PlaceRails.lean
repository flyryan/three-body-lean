import PlaceAvailable

/-! Separate the base and altitude axes. At the target the altitude direction may disappear. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] [CharZero E] {t : Edge} {x : Idx → E} {p q : Bool → V E}


lemma rails (i : Along t p x) :
    ∃ y g : E, x=y • rail t p false+g • rail t p true := by
  obtain ⟨a,h⟩ := i false
  obtain ⟨b,l⟩ := i true
  refine ⟨a,b,?_⟩
  have e (j) : Axial.axis t j x=Axial.axis t j (a • rail t p false+b • rail t p true) := by
    rw [Axial.add,Axial.scale,Axial.scale,read_rail,read_rail]
    cases j
    · simp only [↓reduceIte,Bool.false_eq_true,smul_zero,add_zero,h]
    simp only [↓reduceIte,Bool.true_eq_false,smul_zero,zero_add,l]
  exact Stretch.unique (t:=t) (e false) (e true)

lemma railNZ (l : p false≠0) (t : Edge) : rail t p false≠0 := by
  intro k
  have i := congrArg (Axial.axis t false) k
  rw [read_rail,zero_axis,ite_eq_left rfl] at i
  exact l i

lemma railInd (l : p true≠0) (t : Edge) (x : E) : rail t p true≠x • rail t p false := by
  intro k
  have i := congrArg (Axial.axis t true) k
  rw [read_rail,ite_eq_left rfl,Axial.scale,read_rail,ite_eq_right (by decide),smul_zero] at i
  exact l i

omit [CharZero E] in
lemma follows (r : ∀ j, ∃ a : E, p j=a • q j) (l : Along t p x) : Along t q x := by
  intro j
  obtain ⟨a,i⟩ := r j
  obtain ⟨b,v⟩ := l j
  exact ⟨b*a,by rw [v,i,smul_smul]⟩

end
end Three.Place
