import PlaceSigns

/-! Polynomial equations transfer from two generic sign choices to either sign at a real target. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E F G : Type} [Field E] [Field F] [Field G]
  {c : ℝ →+* E} {g : ℝ →+* F} {b : ℝ →+* G}
  {x u : E} {y v : F}


open MvPolynomial
variable {k : Link c g}

lemma signs {ι : Type} {r s : ι → E} {t : ι → F}
    (h : ∀ i, Signs k x y (r i) (s i) (t i)) (z : k.rel (x*x) (y*y)) (f : MvPolynomial ι ℝ) :
    Signs k x y (eval₂ c r f) (eval₂ c s f) (eval₂ g t f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [eval₂_C,eval₂_C,eval₂_C];exact Signs.fixed (k.const _)
  | add a b l w => rw [eval₂_add,eval₂_add,eval₂_add];exact l.add w
  | mul_X a i l =>
    rw [eval₂_mul,eval₂_mul,eval₂_mul,eval₂_X,eval₂_X,eval₂_X]
    exact Signs.mul z l (h i)

theorem transfer [CharZero E] {r u v : Idx → E} {s w d : Idx → F}
    (q : k.vec r s) (p : k.vec u w) (m : k.vec v d)
    (z : k.rel (x*x) (y*y)) (n : x≠0) (f : CartesianRing)
    (i : eval₂ c (Sum.elim (x • u+v) r) f=0)
    (j : eval₂ c (Sum.elim ((-x) • u+v) r) f=0) :
    eval₂ g (Sum.elim (y • w+d) s) f=0 := by
  refine Signs.zero n (signs ?_ z f) i j
  rintro (l|l)
  · exact (Signs.mul z (Signs.root k x y) (Signs.fixed (p l))).add (Signs.fixed (m l))
  exact Signs.fixed (q l)

end
end Three.Place
