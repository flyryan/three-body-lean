module

public import ThreeBody.SpatialCongruenceFifteen
public import ThreeBody.SpatialCongruenceSignal
public import ThreeBody.SpatialCongruenceTranspose

/-! # Counting the motions with a given three-distance record -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


def Ambiguous (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) :=
  ∃ Q W F g, MaximalFlight M Q W F g ∧ Sundman.ordinary Q ∧
    History D F f g ∧ ¬Together P V Q W D F f g

namespace Count
open Sides.Exact

def test {R : Type} [Zero R] (v : Readout R) :=
  Sides.equal v.length ∧ Sides.equal v.slope ∧ Sides.equal v.speed ∧ v.signed ≠ 0

instance testDec {R : Type} [Zero R] [DecidableEq R] (v : Readout R) :
    Decidable (test v) := by unfold test;infer_instance

lemma real_test (P V : Triple3) :
    test (input P V) ↔ Uniform P V ∧ skew P V ≠ 0 := by
  simp only [test,input,Sides.equal,Uniform,rows,data,Prod.mk.injEq]
  tauto

lemma transfer (p : Readout ℚ) : test p ↔ test (Readout.map (fun r : ℚ => (r:ℝ)) p) := by
  simp only [test,Sides.equal,Readout.map,ThreeValues.map]
  norm_cast

/-- Zero flags starting positions that already coincide. The values 1 and
2 count classes modulo one fixed change of inertial frame. -/
def run (P V : List3) : ℕ :=
  if valid P then if test (Sides.Exact.terms P V) then 2 else 1 else 0

theorem invalid (P V : List3) : run P V = 0 ↔ ¬Sundman.ordinary (Exact.lift P) := by
  rw [←valid_iff,run]
  split_ifs <;> simp_all

theorem checked {p v : List3} (H : MaximalFlight M (Exact.lift p) (Exact.lift v) D f)
    (ho : Sundman.ordinary (Exact.lift p)) :
    (run p v = 2 ↔ Ambiguous M (Exact.lift p) (Exact.lift v) D f) ∧
    (run p v = 1 ↔ ¬Ambiguous M (Exact.lift p) (Exact.lift v) D f) := by
  have he : test (Sides.Exact.terms p v) ↔ Ambiguous M (Exact.lift p) (Exact.lift v) D f := by
    rw [transfer,terms_cast,real_test,Ambiguous,ambiguous_iff H ho]
  rw [run,←he]
  have hv := (valid_iff p).mpr ho
  split_ifs <;> simp_all

theorem examples :
    run Sides.Exact.regular Sides.Exact.turn = 2 ∧ run Sides.Exact.regular 0 = 1 ∧ run Sides.Exact.regular left = 1 ∧
    run right rightPlus = 1 ∧ run 0 0 = 0 := by
  norm_num [Count.run,test,valid,Sides.equal,Sides.Exact.terms,Sides.Exact.products,
    Sides.Exact.dot,Sides.Exact.regular,Sides.Exact.turn,left,right,rightPlus]

end Count

end ThreeBody.Space.Congruence
