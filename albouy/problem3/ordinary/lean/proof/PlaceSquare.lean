import PlaceEnergy

/-! Orthogonal splitting of the kinetic form determines the square of the remaining velocity coefficient. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E F : Type} [Field E] [Field F] {c : ℝ →+* E} {g : ℝ →+* F}
  {u v : Idx → E} {a b : Idx → F} {x : E} {y : F} {m : Data} {k : Link c g}


lemma splitWeight (z : weight m c u v=0) (x : E) :
    weight m c (x • u+v) (x • u+v)=weight m c u u*(x*x)+weight m c v v := by
  simpa only [one_smul,mul_one] using orthog m c u v x 1 z

lemma square [LinearOrder F] [IsStrictOrderedRing F] (p : k.vec u a) (q : k.vec v b)
    (o : weight m c u v=0) (j : a≠0)
    (t : k.rel (weight m c (x • u+v) (x • u+v))
      (weight m g (y • a+b) (y • a+b))) :
    k.rel (x*x) (y*y) := by
  have z := k.vanish (k.weightMap m p q) o
  rw [splitWeight o,splitWeight z] at t
  have d := k.weightMap m p p
  have i := (Oval.positive m g j).ne'
  have f := k.div (k.sub t (k.weightMap m q q)) d i
  rwa [add_sub_cancel_right,add_sub_cancel_right,mul_div_cancel_left₀ _ (k.nz d i),
    mul_div_cancel_left₀ _ i] at f

end
end Three.Place
