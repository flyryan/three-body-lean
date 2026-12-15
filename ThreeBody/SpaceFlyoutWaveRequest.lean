module

public import ThreeBody.SpaceFlyoutWaveEvaluate

/-! # Speed and energy as alternative input measurements -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
def outer (n : ℕ) : Ball :=
  plus (invert n (sqrtBall n (point n (998801/4))))
    (invert n (sqrtBall n (point n (1001201/4))))

lemma ext_value :
    Tilt.external = (√(998801/4:ℝ))⁻¹ + (√(1001201/4:ℝ))⁻¹ := by
  unfold Tilt.external
  rw [add_comm,one_div,one_div]
  congr 2 <;> symm <;> apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr
  all_goals norm_num [norm3,Tilt.initial,Tilt.base,Tilt.axis]

lemma outer_ok (hn : 0 < n) : Holds n (outer n) Tilt.external := by
  have h₁ := sqrt_ok (point_ok n (998801/4))
  have h₂ := sqrt_ok (point_ok n (1001201/4))
  push_cast at h₁ h₂
  rw [ext_value]
  exact (invert_ok h₁ ((half hn).trans
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)))).add
      (invert_ok h₂ ((half hn).trans
        ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))))

/-- Input intervals with integer midpoint and radius at precision n.
The true given quantity may be anywhere in the supplied interval. -/
inductive Request
  | speed (p : Ball)
  | energy (e : Ball)
  deriving Repr

namespace Request

def Matches (d : Request) (n : ℕ) (p k : ℝ) : Prop :=
  match d with
  | .speed y => Holds n y p
  | .energy a => Holds n a (Tilt.mass.energyOf Tilt.initial (Tilt.velocity p k))

def velocity (d : Request) (n : ℕ) (spin : Ball) : Ball :=
  match d with
  | .speed y => y
  | .energy a =>
    let P := plus (plus a (unit n)) (outer n)
    let u := times n spin (point n (1/2))
    sqrtBall n (times n (point n 3) (minus P (times n u u)))

lemma speed_ok {d : Request} (hd : d.Matches n p k) (hn : 0 < n)
    (hp : 1 ≤ p) (hb : Holds n b k) : Holds n (d.velocity n b) p := by
  cases d with
  | speed y => exact hd
  | energy a =>
    rw [Matches,Tilt.energy] at hd
    have hu := product_ok hb (point_ok n (1/2))
    have hP := (hd.add (unit_ok n)).add (outer_ok hn)
    have hf := sqrt_ok (product_ok (point_ok n 3) (hP.sub (product_ok hu hu)))
    apply convert_ball hf
    push_cast
    rw [Real.sqrt_eq_iff_eq_sq _ (by linarith)]
    · ring
    · nlinarith [sq_nonneg p]

end Request

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
