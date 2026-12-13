module

public import ThreeBody.SpaceReadPrime
public import ThreeBody.SpaceReadCross
public import ThreeBody.SpatialWindowOutput

/-! # Short dyadic output and strict budgets for both physical programs -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

open Horizon (Plan)
variable {a : Example} {P : Plan} {back : Bool} {h : Genuine a} {tol target : ℚ}

variable {w₀ : Ticket P Point} {b : Search.Box}

theorem rounded {ε : ℚ} (he : 0 < ε) (y : Search.Positions) {x : Triple3}
    (hy : ‖x - Search.realize y‖ < ((ε/2:ℚ):ℝ)) :
    ‖x - Search.realize (compact (outputBits ε) y)‖ < (ε:ℝ) := by
  rw [Rat.cast_div,Rat.cast_ofNat] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Search.realize y) _).trans_lt
    ((add_lt_add hy (compact_error he y)).trans_eq (add_halves _))

def shortOutput (a : Example) (tol : ℚ) (p : Point) :=
  compact (outputBits tol) (a.seed.result p)

theorem Model.short_cross (hm : Model a e z) (he : 0 < tol)
    (hy : Journey.find P (crossing P c a h back j) back target (tol/2) = some w₀) :
    (target:ℝ) ∈ lifetime a.sys.physical e z ∧
      ‖orbit a.sys.physical e z target - Search.realize (shortOutput a tol w₀.2.1)‖ <
        (tol:ℝ) := by
  obtain ⟨ht,hy'⟩ := hm.crossing_ok hy
  exact ⟨ht,rounded he _ hy'⟩

theorem Model.short_impact (hm : Model a e z) (he : 0 < tol)
    (hy : Journey.find P (crossing P c a h back j) back 0 (tol/2) = some w₀) :
    ‖pos a.sys.physical (z 0) - Search.realize (shortOutput a tol w₀.2.1)‖ < (tol:ℝ) :=
  rounded he _ (hm.impact_ok hy)

def directOutput (tol : ℚ) (y : Result) := compact (outputBits tol) y.xyz

theorem Model.short_direct (hm : Model a e z) {hq : Offset q} (he : 0 < tol)
    {y : Result} (hy : aim c a.sys (initial a h c q hq) (initial_global c h hq).ordinary
      (tol/2) b j n = some y) :
    ‖pos a.sys.physical (z 0) - Search.realize (directOutput tol y)‖ < (tol:ℝ) :=
  rounded he _ (aim_reaches (hm.matches _ c hq) hm.run hm.forever (by positivity) hy).2

end Reading

end ThreeBody.Space
