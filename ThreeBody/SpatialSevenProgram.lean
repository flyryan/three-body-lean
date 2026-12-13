module

public import ThreeBody.SpatialCauchy
public import ThreeBody.SpatialSevenForecast

/-! # The rational program applied to the seven-pass data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace TestFlight

open Seven (initial velocities masses vector)

def problem (r : ℚ) : Problem :=
  ⟨3,4,5,1,(![1,3,0],![-2,-1,0],![1,-1,0]),
    (![r/1000000,0,r/1000],![-3*r/4000000,0,-2*r/1000],![0,0,r/1000])⟩

theorem valid (r : ℚ) : (problem r).Valid := by
  change (problem 1).Valid
  decide

theorem parameters (r : ℚ) : ((problem r).system (valid r)).physical = masses := by
  rw [Problem.parameters_ok]
  norm_num [Problem.parameters,problem,Exact.Parameters.real,masses]

theorem embedding (x y z : ℚ) :
    Search.point ![x,y,z] = vector x y z := by
  ext i
  fin_cases i <;> rfl

theorem positions (r : ℚ) : Search.realize (problem r).X = initial := by
  simp only [initial,problem,Search.realize,embedding]
  norm_num

theorem speeds (r : ℚ) : Search.realize (problem r).V = velocities r := by
  simp only [velocities,problem,Search.realize,embedding]
  norm_num

theorem flight_iff (r : ℚ) (D : Set ℝ) (f : ℝ → Triple3) :
    (problem r).Flight (valid r) D f ↔ MaximalFlight masses initial (velocities r) D f := by
  rw [Problem.Flight,parameters,positions,speeds]

theorem spin {r : ℚ} (hr : r ≠ 0) : (problem r).spin (valid r) = true := by
  rw [Problem.spin_iff,System.Rotating,fromTrio_ok,fromTrio_ok,parameters,positions,speeds]
  exact ⟨_,_,Horizon.initial_spin (by exact_mod_cast hr)⟩

/-- The same executable accepts every nonzero rational multiplier of the
initial velocities. No proof about the close approaches enters this result. -/
theorem all_requests {r : ℚ} (hr : r ≠ 0) :
    ∃ f, MaximalFlight masses initial (velocities r) univ f ∧
      ∀ T ε : ℚ, 0 < ε → ∃ y, (∀ l, (problem r).run T ε l = some y) ∧
        y.Correct ε T univ f := by
  obtain ⟨D,f,H⟩ := (problem r).flight (valid r)
  have hf := (flight_iff _ _ _).mp H
  have hd := hf.all _ _ (Horizon.initial_spin (by exact_mod_cast hr))
  subst D
  refine ⟨f,hf,fun T ε he => ?_⟩
  obtain ⟨y,hy⟩ := Problem.always (valid r) (spin hr) T he
  exact ⟨y,hy,Problem.run_ok (valid r) H (hy 0)⟩

theorem at_twelve : ∃ f y, MaximalFlight masses initial (velocities 1) univ f ∧
    (problem 1).run 12 (1/1000000) 0 = some y ∧
    y.Correct (1/1000000) 12 univ f := by
  obtain ⟨f,H,h⟩ := all_requests (r := 1) one_ne_zero
  obtain ⟨y,hy,hok⟩ := h 12 (1/1000000) (by norm_num)
  push_cast at H hok
  exact ⟨f,y,H,hy 0,hok⟩

end TestFlight

end ThreeBody.Space.Enclosures
