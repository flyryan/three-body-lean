import PoleTriangleClock

/-! Sum transverse residues at the first two clocks. -/
namespace Three.PoleTriangle
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule PolePair PoleEdge
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} 

def normal (a b c x y A B p q s : ℝ) :=
  PoleEdge.cross a b x y (-A) B p q s +
  PoleEdge.cross b c y (x+y) (-B) (A-B) q (p+q) s +
  PoleEdge.cross c a (x+y) x (A-B) A (p+q) p s

lemma one (e : Clock a b c x y) (A B p q : ℝ) :
    Read a (normal a b c x y A B p q)
      (-(StraightRows.first A B x y p q+StraightRows.third A B x y p q) /
        (shift3 a b x y)^3) := by
  have k : Read a (PoleEdge.cross b c y (x+y) (-B) (A-B) q (p+q)) 0 :=
    other e.diff e.ac.symm _ _ _ _ _
  apply (((cross_at e.diff x y (-A) B p q).sum k).sum
    (cross_end e.ac (x+y) x (A-B) A (p+q) p)).replace (.of_forall (fun _=>rfl))
  rw [e.left_shift,Odd.neg_pow (by decide : Odd 3),div_neg]
  unfold twist StraightRows.first StraightRows.third
  ring

lemma two (e : Clock a b c x y) (A B p q : ℝ) :
    Read b (normal a b c x y A B p q)
      ((StraightRows.first A B x y p q+StraightRows.second A B x y p q) /
        (shift3 a b x y)^3) := by
  have k : Read b (PoleEdge.cross c a (x+y) x (A-B) A (p+q) p) 0 :=
    other e.cb e.diff.symm _ _ _ _ _
  apply (((cross_end e.diff x y (-A) B p q).sum
    (cross_at e.cb y (x+y) (-B) (A-B) q (p+q))).sum k).replace (.of_forall (fun _=>rfl))
  rw [e.right_shift,Odd.neg_pow (by decide : Odd 3),div_neg]
  unfold twist StraightRows.first StraightRows.second
  ring

end
end Three.PoleTriangle
