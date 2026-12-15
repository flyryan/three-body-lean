module

public import ThreeBody.SpaceFlyoutReduceForward

/-! # Direct kernel enclosure of the net tidal impulse -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
open Enclosures
variable {p k : ℝ} {n : ℕ} {l r : ℚ} {f : Wave.Numerical.Formula}
  {d : Wave.Numerical.Request} {C : Config} {b : Ball}

/-- Enclose the change alone so a common starting interval cancels exactly. -/
def impulseBound (f : Wave.Numerical.Formula) (d : Wave.Numerical.Request)
    (n : ℕ) (b : Ball) : Ball :=
  let u := direct n (d.velocity n b) b
  minus (u.evaluate n f.poly) (margin n f.price)

theorem impulse_ok (h : Priced C f) (hp : 1 ≤ p) (ha : C.speed.Allows p)
    (hk : |k| ≤ 1/100000) (hd : d.Matches n p k) (hn : 0 < n)
    (hb : Holds n b k) :
    Holds n (impulseBound f d n b) (Slow.target p k-k) := by
  have he := margin_ok (n:=n) (h hp ha hk)
  have hf := Shift.Probe.value_ok (F:=f) hp hk hn hd hb
  rw [Shift.Probe.value,Wave.Numerical.memo_eq] at hf
  exact convert_ball (hf.sub he) (by ring)

theorem impulse_report (h : Priced C f) (hp : 1 ≤ p) (ha : C.speed.Allows p)
    (hk : |k| ≤ 1/100000) (hd : d.Matches n p k) (hn : 0 < n)
    (hb : Holds n b k) (hw : within n l r (impulseBound f d n b) = true) :
    (l:ℝ) < Slow.target p k-k ∧ Slow.target p k-k < (r:ℝ) :=
  within_ok hw (impulse_ok h hp ha hk hd hn hb)

end Tidal.Shooting.Reduce

end ThreeBody.Space
