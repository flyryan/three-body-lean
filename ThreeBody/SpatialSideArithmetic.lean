module

public import ThreeBody.SpatialSideGerm

/-! # Arithmetic for matching derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

variable {a b c d : Trace} {m n : ℕ}

lemma Same.add (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t + c t) (fun t => b t + d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value,k.value])
  | succ n ih =>
    have hs := ih h.shift k.shift
    refine hs.rise (by rw [h.value,k.value]) ?_ ?_
    · filter_upwards [h.left.diff,k.left.diff] with t ha hc
      exact ha.hasDerivAt.add hc.hasDerivAt
    filter_upwards [h.right.diff,k.right.diff] with t hb hd
    exact hb.hasDerivAt.add hd.hasDerivAt

lemma Same.sub (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t - c t) (fun t => b t - d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value,k.value])
  | succ n ih =>
    have hs := ih h.shift k.shift
    refine hs.rise (by rw [h.value,k.value]) ?_ ?_
    · filter_upwards [h.left.diff,k.left.diff] with t ha hc
      exact ha.hasDerivAt.sub hc.hasDerivAt
    filter_upwards [h.right.diff,k.right.diff] with t hb hd
    exact hb.hasDerivAt.sub hd.hasDerivAt

lemma Same.mul (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t * c t) (fun t => b t * d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value,k.value])
  | succ n ih =>
    have hs := (ih h.shift k.drop).add (ih h.drop k.shift)
    refine hs.rise (by rw [h.value,k.value]) ?_ ?_
    · filter_upwards [h.left.diff,k.left.diff] with t ha hc
      exact ha.hasDerivAt.mul hc.hasDerivAt
    filter_upwards [h.right.diff,k.right.diff] with t hb hd
    exact hb.hasDerivAt.mul hd.hasDerivAt

lemma Same.scale (r : ℝ) (h : Same n a b) : Same n (fun t => r*a t) (fun t => r*b t) :=
  (Same.const _ _).mul h

lemma Same.sq (h : Same n a b) : Same n (fun t => a t ^ 2) (fun t => b t ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma Same.cube (h : Same n a b) : Same n (fun t => a t ^ 3) (fun t => b t ^ 3) := by
  simpa only [pow_succ] using h.sq.mul h

end ThreeBody.Space.Sides
