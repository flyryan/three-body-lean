import DoubleLateral

/-! The alternating sum on the four sheets of a pair. -/
namespace Three.DoublePolar
noncomputable section
open ExitPolar ExitHermite ExitPair DoublePair
variable {A E : Type} [CommRing A] [Field E]

def addend (a b c q k : A) (p r : Fin 4 → A) :=
  a*k*p 1*(b*q*r 0+c*r 1)

def both (a b c q u v x y w k l : A) (p r : Fin 4 → A) :=
  pair a b c q u v (x+a^3*k) (y+b^3*l) w p r +
    (addend a b c q k p r + addend b a c (-q) l r p)

lemma planar (a b c q u v k l : A) (p r : Fin 4 → A) :
    both a b c q u v 0 0 0 k l p r =
    DoubleLateral.side a b c q u k p r + DoubleLateral.side b a c (-q) v l r p := by
  simp only [both,ExitPolar.pair,addend,DoubleLateral.side,zero_add,zero_mul,add_zero]
  abel

lemma normal (a b c q u v x y w : A) (p r : Fin 4 → A) :
    both a b c q u v x y w 0 0 p r = pair a b c q u v x y w p r := by
  simp [both,addend]

lemma even_extra (a b c q k t p : E) {r z : E} (n : r≠0) (o : z≠0) :
    addend a b c q k (poles t r) (poles p z) +
      addend a b c q k (poles t (-r)) (poles p (-z)) =
    2*(a*k*c+a*k*t*(c*p-b*q)/(r*z)) := by
  simp [addend,poles]
  field_simp
  ring

lemma polynomial (a b h c q u v x y w k l t : E) :
    binary a b h c q u v (x+a^3*k) (y+b^3*l) w t +
      (a*k*t*(c*(t+h)-b*q)+b*l*(t+h)*(c*t-a*(-q)))*size a b h t =
    num a b h c q u v x y w k l t := by
  unfold num binary DoubleHermite.extra DoubleResidue.last
  ring

lemma even (a b h c q u v x y w k l t : E) {r z : E} (n : r≠0) (o : z≠0)
    (d : r^2=radius a t) (e : z^2=radius b (t+h)) :
    both a b c q u v x y w k l (poles t r) (poles (t+h) z) +
    both a b c q u v x y w k l (poles t (-r)) (poles (t+h) (-z)) =
    2*(w+a*k*c+b*l*c+num a b h c q u v x y w k l t/(r*z)^3) := by
  unfold both
  rw [add_add_add_comm,even_pair _ _ _ _ _ _ _ n o d e,
    add_add_add_comm (addend ..),even_extra _ _ _ _ _ _ _ n o,
    even_extra _ _ _ _ _ _ _ o n,← polynomial]
  rw [show size a b h t=r^2*z^2 by rw [d,e];rfl]
  field_simp
  ring

def atRoots (a b h c q u v x y w k l t r z : E) :=
  both a b c q u v x y w k l (poles t r) (poles (t+h) z)

theorem character (a b h c q u v x y w k l t : E) {r z : E} (n : r≠0) (o : z≠0)
    (d : r^2=radius a t) (e : z^2=radius b (t+h)) :
    let F := atRoots a b h c q u v x y w k l t
    F r z - F (-r) z - F r (-z) + F (-r) (-z) =
      4*(num a b h c q u v x y w k l t/(r*z)^3) := by
  dsimp only [atRoots]
  have f := even a b h c q u v x y w k l t n o d e
  have g := even a b h c q u v x y w k l t (neg_ne_zero.mpr n) o
    (by rw [neg_sq,d]) e
  rw [neg_neg,neg_mul,show (-(r*z))^3= -((r*z)^3) by ring,div_neg_eq_neg_div] at g
  linear_combination f-g

end
end Three.DoublePolar
