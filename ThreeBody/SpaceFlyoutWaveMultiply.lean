module

public import ThreeBody.SpaceFlyoutWaveProduct

/-! # Verified multiplication and propagation of already incurred errors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Jet
variable {C : Config} {a d : Jet}
def widen (a : Jet) (c : ℚ) : Jet := ⟨a.series,c+a.error⟩

lemma Holds.widen {err : ℚ} (ha : a.Holds C x b z)
    (hd : ‖w-z‖ ≤ (err:ℝ)*b^(C.order+1)) :
    (a.widen err).Holds C x b w := by
  rw [Holds,Jet.widen]
  simp only [Rat.cast_add,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub w z (a.series.val x)).trans (add_le_add hd ha)

def mul (C : Config) (a d : Jet) : Jet :=
  let f := a.series.data.map (tag C)
  let g := d.series.data.map (tag C)
  let cost := a.error * (tally g + d.error) + tally f * d.error
  ((cross C f g).widen cost).cut

lemma Holds.mul (ha : a.Holds C x b z) (hd : d.Holds C x b w)
    (hx : Region x p b) (hp : C.speed.Allows p) : (mul C a d).Holds C x b (z*w) := by
  apply Holds.cut
  apply (cross_ok hx hp a.series d.series).widen
  rw [tally_eq,tally_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,add_mul]
  rw [show z*w-a.series.val x*d.series.val x =
      (z-a.series.val x)*w+a.series.val x*(w-d.series.val x) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,mul_right_comm (a.error:ℝ)]
    exact mul_le_mul ha (hd.bound hx hp) (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (a.series.quick hx hp) hd (norm_nonneg _)
    ((norm_nonneg _).trans (a.series.quick hx hp))

def sqr (C : Config) (a : Jet) : Jet := mul C a a

lemma Holds.sqr (ha : a.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p) :
    (sqr C a).Holds C x b (z^2) := by rw [sq];exact ha.mul ha hx hp

def normCost (C : Config) (a : Jet) := a.series.weight C.speed+a.error

lemma Holds.small (h : a.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p)
    {q : ℚ} (hc : normCost C a ≤ q) : ‖z‖ ≤ (q:ℝ) :=
  (h.bound hx hp).trans (by exact_mod_cast hc)

def cancel (a : Jet) := a.series.trim.data.isEmpty

lemma Holds.residual (ha : a.Holds C x b z) (hc : a.cancel = true) :
    ‖z‖ ≤ (a.error:ℝ)*b^(C.order+1) := by
  have he : a.series.trim.data = [] := List.isEmpty_iff.mp hc
  rw [Holds,←Series.trim_val,Series.val,he] at ha
  simpa only [Series.total,List.map_nil,List.sum_nil,sub_zero] using ha

end Jet

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
