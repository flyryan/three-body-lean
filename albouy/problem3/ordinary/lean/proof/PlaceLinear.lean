import PlaceVector

/-! Coordinate reconstruction and linear operations through a specialization. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E F G : Type} [Field E] [Field F] [Field G]
  {c : ℝ →+* E} {g : ℝ →+* F} {b : ℝ →+* G}
  {x u : E} {y v : F}


namespace Link
variable (l : Link c g)

lemma map_arrange [CharZero F] (t : Edge) {a p : V E} {d q : V F}
    (h : l.vec a d) (k : l.vec p q) : l.vec (arrange t a p) (arrange t d q) := by
  rintro (i|i)
  · cases t
    · exact h i
    · exact l.div (l.sub (k i) (h i)) l.two two_ne_zero
    exact l.div (l.plus (h i) (k i)) l.two two_ne_zero
  cases t
  · exact l.div (l.sub (k i) (h i)) l.two two_ne_zero
  · exact h i
  exact l.div (l.sub (h i) (k i)) l.two two_ne_zero

lemma slide [CharZero F] (t : Edge) (j) {a : V E} {d : V F}
    (h : l.vec a d) : l.vec (Stretch.slide t j a) (Stretch.slide t j d) := by
  cases j
  · exact l.map_arrange t h l.nil
  exact l.map_arrange t l.nil h

lemma columns [CharZero F] [CharZero E] (t : Edge) {r : Idx → E} {s : Idx → F}
    (a : l.vec (B t r) (B t s)) (h : l.vec (Axial.H t r) (Axial.H t s)) :
    l.vec r s := by
  have i : l.vec (Axial.axis t false r) (Axial.axis t false s) := a
  have j : l.vec (Axial.axis t true r) (Axial.axis t true s) := h
  have e := l.map_arrange t i j
  rwa [joinAxes,joinAxes] at e

open MvPolynomial
lemma eval {ι : Type} {x : ι → E} {y : ι → F} (e : l.vec x y) (f : MvPolynomial ι ℝ) :
    l.rel (eval₂ c x f) (eval₂ g y f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [eval₂_C,eval₂_C];exact l.const _
  | add a b p q => rw [eval₂_add,eval₂_add];exact l.plus p q
  | mul_X a i p => rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X];exact l.times p (e i)
end Link

end
end Three.Place
