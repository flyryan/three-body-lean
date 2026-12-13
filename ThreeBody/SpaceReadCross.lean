module

public import ThreeBody.SpaceReadTravel

/-! # Recovering the trajectory from a prepared ordinary center -/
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

structure Journey where
  origin : Point
  vectors : ℕ
  runs : ℕ
  trip : Store

/-- The seed data are consumed only to construct a generic finite initial
enclosure and field parameters. Tables on the return leg are recomputed. -/
def crossing (P : Plan) (c : Circuit.Plan) (a : Example) (h : Genuine a)
    (back : Bool) (j : ℕ) : Journey :=
  let b := retreat P c a h back j
  ⟨b.1,b.2.1,b.2.2,alongLine P (tables P c a h) b.1 back⟩

def Journey.find (P : Plan) (J : Journey) (back : Bool) (target tol : ℚ) :=
  findAlong P J.trip.cache back target tol

def Seed.massSum (d : Seed) := d.params.inv₁⁻¹ + d.params.inv₂⁻¹ + d.params.inv₃⁻¹

def Seed.result (d : Seed) (p : Point) :=
  p.positions (d.params.inv₂⁻¹ / d.massSum) (d.params.inv₃⁻¹ / d.massSum)

lemma Seed.result_ok {D : Seed} (hs : D.Spec M e A) (p : Point) :
    Search.realize (D.result p) = projected M p.real := by
  have h₁ : (D.params.inv₁:ℝ) = M.m₁⁻¹ := hs.1.inv₁
  have h₂ : (D.params.inv₂:ℝ) = M.m₂⁻¹ := hs.1.inv₂
  have h₃ : (D.params.inv₃:ℝ) = M.m₃⁻¹ := hs.1.inv₃
  apply Point.positions_eq
  all_goals simp [massSum,h₁,h₂,h₃,Masses.total]

theorem Model.crossing_count (hm : Model a e z) (P : Plan) (c : Circuit.Plan)
    (h : Genuine a) (back : Bool) (j : ℕ) :
    let J := crossing P c a h back j
    J.vectors = j * Horizon.Shared.terms (preparation P j) ∧
    J.trip.vectors = (P.steps+1)*Horizon.Shared.terms P ∧
    j ≤ J.runs ∧ P.steps+1 ≤ J.trip.runs := by
  have ho := hm.retreat_count P c h back j
  have ht := along_count (hm.tables_ok P c h) (batch_runs P _)
    (retreat P c a h back j).1 back
  exact ⟨ho.1,ht.1,ho.2,ht.2⟩

theorem Model.crossing_ok (hm : Model a e z) {w₀ : Ticket P Point}
    (hy : Journey.find P (crossing P c a h back j) back target tol = some w₀) :
    (target:ℝ) ∈ lifetime a.sys.physical e z ∧
      ‖orbit a.sys.physical e z target - Search.realize (a.seed.result w₀.2.1)‖ <
        (tol:ℝ) := by
  rw [Seed.result_ok hm.spec]
  exact along_ok hm.run (hm.tables_ok P c h) (hm.retreat_ok P c h back j) hy

theorem Model.impact_ok (hm : Model a e z) {w₀ : Ticket P Point}
    (hy : Journey.find P (crossing P c a h back j) back 0 tol = some w₀) :
    ‖pos a.sys.physical (z 0) - Search.realize (a.seed.result w₀.2.1)‖ < (tol:ℝ) := by
  have he := (hm.crossing_ok hy).2
  rwa [Rat.cast_zero,hm.run.starts.1] at he

end Reading

end ThreeBody.Space
