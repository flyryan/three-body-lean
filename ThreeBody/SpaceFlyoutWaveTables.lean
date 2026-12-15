module

public import ThreeBody.SpaceFlyoutWaveLookup

/-! # Checking the launch radicals and all power tables -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
lemma convert_ball (h : Holds n a x) (hy : x=y) : Holds n a y := hy ▸ h

lemma freq_bounds (hk : |k| ≤ 1/200000) :
    1/2 ≤ frequency k ∧ frequency k ≤ 1 := by
  have ht := sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2
  rw [frequency]
  constructor
  · exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  · simpa using Real.sqrt_le_sqrt
      (show 1-k^2/4 ≤ (1:ℝ) by linarith [sq_nonneg k])

lemma five (hn : 0 < n) :
    Holds n (invert n (sqrtBall n (point n 5))) (√5)⁻¹ := by
  have hr := sqrt_ok (point_ok n 5)
  norm_num at hr
  exact invert_ok hr ((half hn).trans
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)))

lemma make_ok (hn : 0 < n) (hp : 1 ≤ p) (hk : |k| ≤ 1/200000)
    (ha : Holds n a p) (hb : Holds n b k) : Models (make n a b) n p k := by
  have hu := convert_ball (product_ok hb (point_ok n (1/2))) (y:=k/2) (by push_cast;ring)
  have hf := sqrt_ok ((unit_ok n).sub (product_ok hu hu))
  have hf' := convert_ball hf (y:=frequency k) (by rw [frequency];congr 1;ring)
  obtain ⟨h₁,h₂⟩ := freq_bounds hk
  have hi := invert_ok hf' ((half hn).trans h₁)
  have hd : 1 ≤ p/frequency k := (one_le_div (by linarith : 0 < frequency k)).mpr (h₂.trans hp)
  refine ⟨table_ok ?_,table_ok ?_,signed_ok ?_ ((half hn).trans (by linarith)),
    table_ok ?_,table_ok ?_,hi⟩
  · exact convert_ball (product_ok (hf'.sub hu) (five hn)) (by rw [left,div_eq_mul_inv _ (√5)])
  · exact convert_ball (product_ok (hf'.add hu) (five hn)) (by rw [right,div_eq_mul_inv _ (√5)])
  · exact convert_ball (product_ok ha hi) (div_eq_mul_inv _ _).symm
  · exact convert_ball (product_ok (product_ok hb hf') (point_ok n (3/4))) (by push_cast;ring)
  · exact convert_ball (product_ok (product_ok hi hi) (point_ok n (1/500))) (by
      have hfpos : 0 < frequency k := by linarith
      push_cast;field_simp)

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
