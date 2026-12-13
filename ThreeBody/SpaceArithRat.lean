module

public import ThreeBody.SpaceArithJets

/-! # A concrete backend for exact rational compactified initial states -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

def rational : Ops ℚ := ⟨id,(·+·),(·-·),(·*·)⟩

def Exact (q : ℚ) (x : ℝ) : Prop := (q:ℝ) = x

theorem rational_models : Models rational Exact where
  literal _ := rfl
  add := by
    intro x y a b ha hb
    change (x:ℝ) = a at ha
    change (y:ℝ) = b at hb
    change ((x+y:ℚ):ℝ) = a+b
    rw [Rat.cast_add,ha,hb]
  sub := by
    intro x y a b ha hb
    change ((x-y:ℚ):ℝ) = a-b
    rw [Rat.cast_sub,show (x:ℝ) = a from ha,show (y:ℝ) = b from hb]
  mul := by
    intro x y a b ha hb
    change ((x*y:ℚ):ℝ) = a*b
    rw [Rat.cast_mul,show (x:ℝ) = a from ha,show (y:ℝ) = b from hb]

theorem jets_exact {P : Params ℚ} {M : Masses} {e δ : ℝ}
    {x : Sphere} {v : Coord → ℚ} (hp : Represents Exact P M e δ) (hv : Tracks Exact v x)
    {k n : ℕ} (hk : k ≤ n) (i : Coord) :
    ((jets rational P v n k i : ℚ):ℝ) = sample (seriesTerm M e δ x k) i :=
  jets_spec rational_models hp hv hk i

end Arithmetic

end ThreeBody.Space
