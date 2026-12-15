module

public import ThreeBody.SpaceFlyoutReduceLaunch
public import ThreeBody.SpaceFlyoutShiftEngine

/-! # Numerical certificates for nonzero final angular momentum -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
open Enclosures
variable {p k : ℝ} {n : ℕ} {l r : ℚ} {f : Wave.Numerical.Formula}
  {d : Wave.Numerical.Request} {C : Config} {b : Ball}

/-- Evaluate directly in the kernel. The residual error covers the whole future. -/
def output (f : Wave.Numerical.Formula) (d : Wave.Numerical.Request)
    (n : ℕ) (b : Ball) : Ball :=
  let u := direct n (d.velocity n b) b
  plus b (minus (u.evaluate n f.poly) (margin n f.price))

theorem output_ok (h : Priced C f) (hp : 1 ≤ p) (ha : C.speed.Allows p)
    (hk : |k| ≤ 1/100000) (hd : d.Matches n p k) (hn : 0 < n)
    (hb : Holds n b k) :
    Holds n (output f d n b) (Slow.target p k) := by
  have he := margin_ok (n:=n) (h hp ha hk)
  have hf := Shift.Probe.value_ok (F:=f) hp hk hn hd hb
  rw [Shift.Probe.value,Wave.Numerical.memo_eq] at hf
  exact convert_ball (hb.add (hf.sub he)) (by ring)

theorem report_ok (h : Priced C f) (hp : 1 ≤ p) (ha : C.speed.Allows p)
    (hk : |k| ≤ 1/100000) (hd : d.Matches n p k) (hn : 0 < n)
    (hb : Holds n b k) (hw : within n l r (output f d n b) = true) :
    (l:ℝ) < Slow.target p k ∧ Slow.target p k < (r:ℝ) :=
  within_ok hw (output_ok h hp ha hk hd hn hb)

end Tidal.Shooting.Reduce

end ThreeBody.Space
