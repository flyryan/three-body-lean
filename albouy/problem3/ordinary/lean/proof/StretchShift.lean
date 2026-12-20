import StretchCuts

/-! Independent translations of either one of the two axes. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial

def slide {E : Type} [Field E] (t : Edge) (j : Bool) (w : V E) :=
  if j then arrange t 0 w else arrange t w 0

lemma selfSlide {E : Type} [Field E] [CharZero E] (t : Edge) (j) (w : V E) :
    Axial.axis t j (slide t j w)=w := by
  cases j
  · exact (base_alt t w 0).1
  exact (base_alt t 0 w).2

lemma otherSlide {E : Type} [Field E] [CharZero E] {i j : Bool}
    (k : i≠j) (t : Edge) (w : V E) : Axial.axis t i (slide t j w)=0 := by
  cases i <;> cases j
  · exact False.elim (k rfl)
  · exact (base_alt t 0 w).1
  · exact (base_alt t w 0).2
  exact False.elim (k rfl)

def shift (t : Edge) (j : Bool) (a : Fin 3) : R → R :=
  derivVec (C ∘ slide t j (unit a))

lemma shiftLaw (t) (j) (a) : Law (shift t j a) := deriv_law _

lemma effect (t) (j) (a) (b) (w : V ℝ) (i l) :
    shift t j a (axisLin t b w i l)=
    C (w i*Axial.axis t b (slide t j (unit a)) l-w l*Axial.axis t b (slide t j (unit a)) i) := by
  have d := shiftLaw t j a
  have g (r) : shift t j a (C r)=0 := derivVec_C _ _
  have e : shift t j a ∘ Axial.axis t b X=C ∘ Axial.axis t b (slide t j (unit a)) := by
    rw [diff d,show shift t j a ∘ X=C ∘ slide t j (unit a) from funext (derivVec_X _),hom]
  have h (l) : shift t j a (Axial.axis t b X l)=C (Axial.axis t b (slide t j (unit a)) l) :=
    congrFun e l
  rw [axisLin,d.sub,prodD d,prodD d,g,g,h,h,map_sub,map_mul,map_mul,zero_mul,
    zero_mul,zero_add,zero_add]

end
end Three.Stretch
