module

public import ThreeBody.SpaceSharedCartesian

/-! # The same executable cache answers every rational time query in the prescribed window -/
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

open Enclosures (Problem fromTrio fromTrio_ok)
variable {d : Problem} {R₀ : ℝ} {y₀ : Search.Positions}

theorem cache_success (h : d.Valid)
    (hs : (d.system h).physical.angular (Search.realize d.X) (Search.realize d.V) x y ≠ 0)
    (hp : Suitable P (d.system h).physical (Search.realize d.X) (Search.realize d.V)
      x y (chart d h) R₀ tol) (c : Circuit.Plan) :
    ∃ C, makeCache P c d = some C ∧
      ∀ target : ℚ, |(target:ℝ)| ≤ |R₀| →
        ∃ y₀, forecast P C d target tol = some y₀ ∧ ask P c d target tol = some y₀ ∧
          ∀ D f, d.Flight h D f →
            (target:ℝ) ∈ D ∧ ‖f target - Search.realize y₀‖ < (tol:ℝ) := by
  let C := (machine P c d h).build P.steps
  have hc : makeCache P c d = some C := by rw [makeCache,dite_eq_left h]
  refine ⟨C,hc,fun target ht => ?_⟩
  have he : (lookup P C target tol).isSome = true :=
    lookup_complete (chart_covers h) hs hp (machine_ok P c h).accurate ht
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp he
  have hh : forecast P C d target tol = some (absolute d target w.2.1) := by
    rw [forecast,hw,Option.map_some]
  refine ⟨_,hh,?_,?_⟩
  · rw [ask_eq,hc,Option.bind_some,hh]
  obtain ⟨_,h₁⟩ := forecast_ok hc hh
  exact h₁

/-- The bound comes from the physical inputs. It can be vast. No bound on
the required precision-refinement passes is part of this statement. -/
theorem cartesian_window (h : d.Valid) (hs : d.spin h = true)
    (R₀ : ℝ) (he : 0 < tol) :
    ∃ x y : E,
      let M := (d.system h).physical
      let X := Search.realize d.X
      let V := Search.realize d.V
      let P := flightBudget M X V x y (chart d h) R₀ tol
      M.angular X V x y ≠ 0 ∧ ∀ c : Circuit.Plan,
        ∃ C, makeCache P c d = some C ∧
          ∀ target : ℚ, |(target:ℝ)| ≤ |R₀| →
            ∃ y₀, forecast P C d target tol = some y₀ ∧ ask P c d target tol = some y₀ ∧
              ∀ D f, d.Flight h D f →
                (target:ℝ) ∈ D ∧ ‖f target - Search.realize y₀‖ < (tol:ℝ) := by
  obtain ⟨x,y,hxy⟩ := d.spin_ok h hs
  rw [fromTrio_ok,fromTrio_ok] at hxy
  have hε : 0 < (tol:ℝ) := by exact_mod_cast he
  exact ⟨x,y,hxy,cache_success h hxy (suitable (chart_covers h) hxy R₀ hε)⟩

end Shared
end Horizon

end ThreeBody.Space
