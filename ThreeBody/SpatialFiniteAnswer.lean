module

public import ThreeBody.SpatialInitialBudget

/-! # A physical accuracy guarantee for every successful rounded pair of probes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

def roundedPosition (M : Masses) (X V : Triple3) (T : ℝ) (A : Sphere) :=
  restoreAt M X V T (projected M A)

/-- Soundness with arbitrary admissible numerical errors, including step
errors that vary with the choice of endpoint. -/
theorem physical_rounding (H : MaximalFlight M X V D f) (hi : Covers i X)
    (hA : Probe M (M.energyOf X V) (starting M X V i) back m bits l A)
    (hB : Probe M (M.energyOf X V) (starting M X V i) back m bits r' B)
    (hb : Bracket T ε ((1/2:ℝ)^bits) l r' A B) :
    T ∈ D ∧ ‖f T - roundedPosition M X V T A‖ < ε := by
  obtain ⟨z,H',h₀⟩ := (hi.ready M V).run
  have h := H.unique (H'.maximal hi.ordinary)
  rw [starting,←h₀] at hA hB
  obtain ⟨ht,he⟩ := result H'.motion hA hB hb
  have hT : T ∈ D := by rwa [h.1]
  refine ⟨hT,?_⟩
  rw [h.2 hT,roundedPosition]
  change ‖restoreAt M X V T _ - restoreAt M X V T _‖ < ε
  rwa [restore_sub]

def Answers (P : Plan) (M : Masses) (X V : Triple3) (i : Choices)
    (T ε : ℝ) (f : ℝ → Triple3) :=
  ∃ back : Bool, ∃ m ≤ P.steps, ∃ k ≤ P.nodes, ∀ A B,
    Probe M (M.energyOf X V) (starting M X V i) back m P.bits (left P.nodes k) A →
    Probe M (M.energyOf X V) (starting M X V i) back m P.bits (right P.nodes k) B →
    Bracket T ε ((1/2:ℝ)^P.bits) (left P.nodes k) (right P.nodes k) A B ∧
      ‖f T - roundedPosition M X V T A‖ < ε

theorem guaranteed (H : MaximalFlight M X V D f) (hi : Covers i X)
    (hp : Planned P M (M.energyOf X V) (starting M X V i) T ε) :
    Answers P M X V i T ε f := by
  obtain ⟨back,m,hm,k,hk,hc⟩ := hp
  refine ⟨back,m,hm,k,hk,fun A B ha hb => ?_⟩
  have ht := hc A B ha hb
  exact ⟨ht,(physical_rounding H hi ha hb ht).2⟩

/-- Quantifiers in order. The orbit is unique, the budget precedes the search,
and one candidate works even against all allowed roundings. -/
theorem finite_answer (hx : Sundman.ordinary X) (h : M.angular X V x y ≠ 0) :
    ∃ f, MaximalFlight M X V univ f ∧ ∀ T ε : ℝ, 0 < ε → ∀ i : Choices, Covers i X →
      Answers (flightBudget M X V x y i T ε) M X V i T ε f := by
  obtain ⟨D,f,H⟩ := spatial M X V hx
  have he := H.all _ _ h
  subst D
  exact ⟨f,H,fun T _ hε _ hi => guaranteed H hi (before_flight hi h T hε)⟩

end Horizon

end ThreeBody.Space
