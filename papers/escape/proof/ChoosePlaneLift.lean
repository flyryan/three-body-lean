import ChoosePlanePoly

/-! Unit normals are carried by an explicit involution, also when the directions agree. -/
namespace Three.ChoosePlane
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace ZeroPlane MvPolynomial
variable {m : Data} {h : ℝ} {r t : Snapshot} {n e d : V ℝ} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


def axis (n e : V ℝ) := direction n - direction e

lemma across (a : n ≠ 0) (b : e ≠ 0) (i : Frame.inPlane n r) :
    Frame.inPlane e (SpanSpace.flip (axis n e) r) := by
  have l : Frame.inPlane (mirror (axis n e) (direction n)) (SpanSpace.flip (axis n e) r) :=
    carry _ (SpanSpace.scaled i _)
  have y : mirror (axis n e) (direction n) = direction e :=
    align (SpanSpace.unit a) (SpanSpace.unit b)
  rw [y] at l
  have z := SpanSpace.scaled l (len e)
  rw [direction,smul_inv_smul₀ ((length_pos_iff _).mpr b)] at z
  exact z

lemma back (a : n ≠ 0) (b : e ≠ 0) (i : Frame.inPlane e r) :
    Frame.inPlane n (SpanSpace.flip (axis n e) r) := by
  have l : Frame.inPlane (mirror (axis n e) (direction e)) (SpanSpace.flip (axis n e) r) :=
    carry _ (SpanSpace.scaled i _)
  have y : mirror (axis n e) (direction n) = direction e :=
    align (SpanSpace.unit a) (SpanSpace.unit b)
  rw [←y,Orient.undo] at l
  have z := SpanSpace.scaled l (len n)
  rw [direction,smul_inv_smul₀ ((length_pos_iff _).mpr a)] at z
  exact z

lemma forward (a : n ≠ 0) (b : e ≠ 0) (k : r ∈ Curve.flat m h n) :
    SpanSpace.flip (axis n e) r ∈ Curve.flat m h e :=
  ⟨SpanSpace.level _ k.1,across a b k.2⟩

lemma reverse (a : n ≠ 0) (b : e ≠ 0) (k : r ∈ Curve.flat m h e) :
    SpanSpace.flip (axis n e) r ∈ Curve.flat m h n :=
  ⟨SpanSpace.level _ k.1,back a b k.2⟩

end
end Three.ChoosePlane
