module

public import ThreeBody.SpaceSharedFrame

/-! # Validated rational Newtonian inputs and their shared physical series cache -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

open Arithmetic
variable {p q : Point} {w : Array Point} {c : Circuit.Plan} {d₀ : Enclosures.Input}
  {C : Cache Point} {target tol : ℚ}

open Enclosures (Problem fromTrio fromTrio_ok charts)
variable {d : Problem} {a : Driver Point} {y₀ : Search.Positions}

def cartesian (d : Problem) (h : d.Valid) :=
  ((d.system h).initial (fromTrio d.X) (fromTrio d.V) (d.ordinary h)).input

def chart (d : Problem) (h : d.Valid) := charts (fromTrio d.X) (d.ordinary h)

lemma chart_covers (h : d.Valid) : Covers (chart d h) (Search.realize d.X) := by
  rw [←fromTrio_ok]
  exact Enclosures.charts_ok _ _

theorem cartesian_ok (h : d.Valid) :
    let M := (d.system h).physical
    let X := Search.realize d.X
    let V := Search.realize d.V
    let e := M.energyOf X V
    Enclosures.Describes (cartesian d h) M e (width M e) (starting M X V (chart d h)) := by
  dsimp only
  rw [←fromTrio_ok,←fromTrio_ok]
  exact (d.system h).initial_ok _ _ (d.ordinary h)

def machine (P : Plan) (c : Circuit.Plan) (d : Problem) (h : d.Valid) :=
  solver P c (cartesian d h) (feasible P c (cartesian_ok h))

theorem machine_ok (P : Plan) (c : Circuit.Plan) (h : d.Valid) :
    let M := (d.system h).physical
    let X := Search.realize d.X
    let V := Search.realize d.V
    Works P M (M.energyOf X V) (starting M X V (chart d h)) (machine P c d h) :=
  solver_ok P c (cartesian_ok h) _

/-- Compute once. Invalid masses, gravity or a nonordinary input are rejected. -/
def makeCache (P : Plan) (c : Circuit.Plan) (d : Problem) : Option (Cache Point) :=
  if h : d.Valid then some ((machine P c d h).build P.steps) else none

def forecast (P : Plan) (C : Cache Point) (d : Problem) (target tol : ℚ) : Option Search.Positions :=
  (lookup P C target tol).map (fun ticket => absolute d target ticket.2.1)

theorem forecast_ok (hc : makeCache P c d = some C)
    (ho : forecast P C d target tol = some y₀) :
    ∃ h : d.Valid, ∀ D f, d.Flight h D f →
      (target:ℝ) ∈ D ∧ ‖f target - Search.realize y₀‖ < (tol:ℝ) := by
  unfold makeCache at hc
  split at hc
  next h =>
    cases hc
    unfold forecast at ho
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp ho
    refine ⟨h,fun D f H => ?_⟩
    rw [absolute_ok h]
    exact lookup_sound H (chart_covers h) (machine_ok P c h).accurate hw
  contradiction

/-- One direction, for callers interested only in a single signed time. -/
def ask (P : Plan) (c : Circuit.Plan) (d : Problem) (target tol : ℚ) : Option Search.Positions :=
  if h : d.Valid then
    let out := oneWay P (machine P c d h) target tol
    out.1.map (fun ticket => absolute d target ticket.2.1)
  else none

theorem ask_eq (P : Plan) (c : Circuit.Plan) (d : Problem) (target tol : ℚ) :
    ask P c d target tol =
      (makeCache P c d).bind (fun C => forecast P C d target tol) := by
  rw [ask,makeCache]
  split
  next h =>
    simp only [(machine_ok P c h).oneWay_eq,Option.bind_some,forecast]
  rfl

theorem ask_ok (ho : ask P c d target tol = some y₀) :
    ∃ h : d.Valid, ∀ D f, d.Flight h D f →
      (target:ℝ) ∈ D ∧ ‖f target - Search.realize y₀‖ < (tol:ℝ) := by
  rw [ask_eq] at ho
  obtain ⟨C,hc,hy⟩ := Option.bind_eq_some_iff.mp ho
  exact forecast_ok hc hy

end Shared
end Horizon

end ThreeBody.Space
