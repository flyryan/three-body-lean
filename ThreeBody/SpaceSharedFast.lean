module

public import ThreeBody.SpaceSharedWindow

/-! # Uniform physical accuracy from a common two-way cache or one selected direction -/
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

variable {C : Cache Sphere} {a : Driver Sphere} {R₀ : ℝ}

/-- Results for one time query on an already materialized array. -/
def Correct (P : Plan) (M : Masses) (X V : Triple3) (T ε : ℝ) (f : ℝ → Triple3)
    (out : List (Ticket P Sphere) × ℕ) :=
  out.1.length = 4 ∧ out.2 = P.steps.log2+1+2*(P.nodes.log2+1) ∧
  (∃ w ∈ out.1, ValidTicket T ε w) ∧
  ∀ w ∈ out.1, ValidTicket T ε w →
    ‖f T - roundedPosition M X V T w.2.1‖ < ε

theorem correct (H : MaximalFlight M X V D f) (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (hp : Suitable P M X V x y i R₀ ε)
    (hC : Accurate P M (M.energyOf X V) (starting M X V i) C) (ht : |T| ≤ |R₀|) :
    Correct P M X V T ε f (query P C T) := by
  have hc := shortlist_count P C (direction T) (compareAt P T)
  refine ⟨hc.1,hc.2,each_target hi h hp hC ht,?_⟩
  intro w hw hv
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  exact (physical (v := v) H hi hC hv).2

/-- The two-way cache answers any number of queries without further
coefficient generation. A one-way run suffices for a known time direction. -/
def Window (P : Plan) (M : Masses) (X V : Triple3) (i : Choices)
    (R₀ ε : ℝ) (f : ℝ → Triple3) :=
  ∀ a : Driver Sphere, Allowed P M (M.energyOf X V) (starting M X V i) a →
    let full := a.counted P.steps
    full.2 = 2 * (P.steps+1) * tightTerms P.bits (P.steps+1) ∧
      ∀ T : ℝ, |T| ≤ |R₀| →
        let one := a.single (direction T) P.steps
        one.2 = (P.steps+1) * tightTerms P.bits (P.steps+1) ∧
        query P one.1 T = query P full.1 T ∧
        Correct P M X V T ε f (query P full.1 T)

theorem window (H : MaximalFlight M X V D f) (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (hp : Suitable P M X V x y i R₀ ε) : Window P M X V i R₀ ε f := by
  intro a ha
  dsimp only
  rw [ha.price]
  refine ⟨rfl,fun T ht => ?_⟩
  rw [a.single_eq (P := P) _ (Accurate.size ha (direction T))]
  exact ⟨rfl,shortlist_only P _ _ _,correct H hi h hp ha ht⟩

theorem all_queries (hx : Sundman.ordinary X) (h : M.angular X V x y ≠ 0) :
    ∃ f, MaximalFlight M X V univ f ∧ ∀ R₀ ε : ℝ, 0 < ε → ∀ i : Choices, Covers i X →
      Window (flightBudget M X V x y i R₀ ε) M X V i R₀ ε f := by
  obtain ⟨D,f,H⟩ := spatial M X V hx
  have he := H.all _ _ h
  subst D
  exact ⟨f,H,fun R₀ _ hε _ hi => window H hi h (suitable hi h R₀ hε)⟩

open Seven (masses initial velocities)

/-- One budget for all physical position queries from −12 to +12. -/
theorem seven_window :
    let V := velocities 1
    let i := preferred initial
    let ε : ℝ := 1/1000000
    ∃ f, MaximalFlight masses initial V univ f ∧
      Window (flightBudget masses initial V axis₁ axis₂ i 12 ε)
        masses initial V i 12 ε f := by
  obtain ⟨f,H,h⟩ := all_queries ordinary_seven (initial_spin (r := 1) one_ne_zero)
  exact ⟨f,H,h 12 _ (by norm_num) _ (preferred_covers ordinary_seven)⟩

end Shared
end Horizon

end ThreeBody.Space
