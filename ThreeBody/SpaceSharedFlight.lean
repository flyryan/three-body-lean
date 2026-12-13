module

public import ThreeBody.SpaceSharedResult
public import ThreeBody.SpatialSevenForecast

/-! # A single pair of shared chains yields a physical answer within the announced budget -/
@[expose] public section
noncomputable section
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

/-- The charge is the number of 26-entry coefficients generated. A call to the
shared readout makes no new table. The cost of reading the arrays is separate. -/
def Answers (P : Plan) (M : Masses) (X V : Triple3) (i : Choices)
    (T ε : ℝ) (f : ℝ → Triple3) :=
  ∃ v : Trial P, ∀ a : Driver Sphere, Allowed P M (M.energyOf X V) (starting M X V i) a →
    let C := a.build P.steps
    a.counted P.steps = (C,2*(P.steps+1)*tightTerms P.bits (P.steps+1)) ∧
      Pass T ε C v ∧ ‖f T - roundedPosition M X V T (C.read (siteLeft v))‖ < ε

theorem guaranteed (H : MaximalFlight M X V D f) (hi : Covers i X)
    (h : M.angular X V x y ≠ 0) (hp : Suitable P M X V x y i T ε) :
    Answers P M X V i T ε f := by
  obtain ⟨v,hv⟩ := prescribed hi h hp
  refine ⟨v,fun a ha => ?_⟩
  have h' := hv _ ha
  exact ⟨ha.price,h',(physical H hi ha h').2⟩

/-- One plan and a prescribed precision precede every cache build. No
hypothesis on the number, isolation scale or timing of binary encounters. -/
theorem finite_answer (hx : Sundman.ordinary X) (h : M.angular X V x y ≠ 0) :
    ∃ f, MaximalFlight M X V univ f ∧ ∀ T ε : ℝ, 0 < ε → ∀ i : Choices, Covers i X →
      Answers (flightBudget M X V x y i T ε) M X V i T ε f := by
  obtain ⟨D,f,H⟩ := spatial M X V hx
  have he := H.all _ _ h
  subst D
  exact ⟨f,H,fun T _ hε _ hi => guaranteed H hi h (suitable hi h T hε)⟩

/-- A witness using the finite real recurrence for every table. -/
theorem Answers.realized (h : Answers P M X V i T ε f) :
    ∃ C : Cache Sphere, ∃ v : Trial P,
      (reference P M (M.energyOf X V) (starting M X V i)).counted P.steps = (C,cost P) ∧
      Pass T ε C v ∧ ‖f T - roundedPosition M X V T (C.read (siteLeft v))‖ < ε := by
  obtain ⟨v,hv⟩ := h
  exact ⟨_,v,hv _ (reference_allowed _ _ _ _)⟩

open Seven (masses initial velocities)

/-- Position accuracy for the spatial experiment, independent of an encounter census. -/
theorem seven_positions (r : ℝ) (hr : r ≠ 0) :
    ∃ f, MaximalFlight masses initial (velocities r) univ f ∧
      ∀ T ε : ℝ, 0 < ε → ∀ i : Choices, Covers i initial →
      Answers (flightBudget masses initial (velocities r) axis₁ axis₂ i T ε)
        masses initial (velocities r) i T ε f :=
  finite_answer ordinary_seven (initial_spin hr)

theorem twelve :
    let V := velocities 1
    let i := preferred initial
    let ε : ℝ := 1/1000000
    ∃ f, MaximalFlight masses initial V univ f ∧
      Answers (flightBudget masses initial V axis₁ axis₂ i 12 ε)
        masses initial V i 12 ε f := by
  obtain ⟨f,H,h⟩ := seven_positions 1 one_ne_zero
  exact ⟨f,H,h 12 _ (by norm_num) _ (preferred_covers ordinary_seven)⟩

end Shared
end Horizon

end ThreeBody.Space
