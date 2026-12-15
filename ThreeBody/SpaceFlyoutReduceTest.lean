module

public import ThreeBody.SpaceFlyoutReduceForces

/-! # A checker equivalent to the signed polynomial test -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
def init (C : Config) (g : Exterior) : Rates :=
  let U := posRate C g
  let iV := mul C Jet.i (velRate C g)
  let a := cut (U + iV + mul C Jet.i Jet.left)
  let d := cut (U - iV - mul C Jet.i Jet.right)
  let j := work C g
  let r := range C
  let t := pace C g
  ⟨torque C g,fun
    | .turn => Jet.i
    | .work => j
    | .left => a
    | .right => d
    | .barLeft => a.bar
    | .barRight => d.bar
    | .range => r
    | .pace => t⟩

lemma init_eq : init = Rates.init := by
  funext C g
  unfold init
  simp only [posRate_eq,mul_eq,velRate_eq,cut_eq,work_eq,range_eq,pace_eq,torque_eq]
  rfl

def build (C : Config) : Option Rates := (construct C).map (init C)

lemma build_eq : build = Rates.build := by
  funext C
  unfold build
  simp only [construct_eq,init_eq]
  rfl

def test (C : Config) (v : Rates) (P : Series) : Jet :=
  v.force + combine (fun i => mul C (Jet.pure (P.diff i)) (v.component i))

lemma test_eq : test = Series.test := by
  funext C v P
  unfold test
  simp only [mul_eq]
  rfl

def evaluate (C : Config) (v : Rates) (P : Series) : Jet :=
  test C v P + Jet.pure P.correction

lemma evaluate_eq : evaluate = Series.residual := by
  funext C v P
  unfold evaluate
  rw [test_eq]
  rfl

def validate (C : Config) (P : Series) : Option ℚ :=
  match build C with
  | none => none
  | some v =>
    let r := evaluate C v P
    if (0 < C.order) && P.above 1 && (0 ≤ r.error) && cancel r then some r.error else none

theorem validate_eq : validate = verify := by
  funext C P
  unfold validate
  rw [build_eq,evaluate_eq,cancel_eq]
  rfl

end Tidal.Shooting.Reduce

end ThreeBody.Space
