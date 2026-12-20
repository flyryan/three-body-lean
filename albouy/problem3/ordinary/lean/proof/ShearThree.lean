import ShearAdjoin

/-! Extend through the three lengths in sequence using square-class descent. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {L : Type} [Field L] {G H : Subring (E × L)} {r s t : E × L}
  {φ : domain →+* E} {ψ : domain →+* L}


lemma Graph.extend [CharZero E] (x : Graph B G) (u : FieldInside B)
    (a : r*r∈G) (b : s*s∈G) (c : t*t∈G)
    (h : Seven B (r.1*r.1) (s.1*s.1) (t.1*t.1)) :
    ∃ H : Subring (E × L), sound H ∧ G≤H ∧ r∈H ∧ s∈H ∧ t∈H := by
  have fy : ¬Sq (root B r.1 h.ma) (s.1*s.1) := fun z =>
    (square_descent u h.ma h.na h.mb z).elim h.nb h.ba
  have fz : ¬Sq (root B r.1 h.ma) (t.1*t.1) := fun z =>
    (square_descent u h.ma h.na h.mc z).elim h.nc h.ca
  have fzy : ¬Sq (root B r.1 h.ma) (t.1*t.1*(s.1*s.1)) := fun z =>
    (square_descent u h.ma h.na (B.mul_mem h.mc h.mb) z).elim h.cb h.cba
  have fx := root_field u h.ma h.na
  have fxy := root_field fx (old_mem h.ma h.mb) fy
  have uz : ¬Sq (root (root B r.1 h.ma) s.1 (old_mem h.ma h.mb)) (t.1*t.1) :=
    fun z => (square_descent fx _ fy (old_mem h.ma h.mc) z).elim fz fzy
  have y := x.adjoin u a h.ma h.na
  have v := y.adjoin fx (old_mem a b) (old_mem h.ma h.mb) fy
  have w := v.adjoin fxy (old_mem (old_mem a b) (old_mem a c))
    (old_mem (old_mem h.ma h.mb) (old_mem h.ma h.mc)) uz
  refine ⟨_,w.zero,fun _ j => old_mem _ (old_mem _ (old_mem _ j)),
    old_mem _ (old_mem _ (added _)),old_mem _ (added _),added _⟩

end
end Three.Shear
