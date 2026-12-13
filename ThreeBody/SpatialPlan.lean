module

public import ThreeBody.SpatialDecisive

/-! # A finite family of final probes decided before computing a series -/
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

/-- Maximum full steps in either direction, subdivisions of the final unit
interval and accuracy bits for the state. -/
structure Plan where
  steps : ℕ
  nodes : ℕ
  bits : ℕ

structure Fits (P : Plan) (M : Masses) (e T ε b L : ℝ) : Prop where
  far : aim (width M e) L ≤ P.steps
  pos : 0 < P.nodes
  fine : Margins M e T ε b (spacing P.nodes) ((1/2:ℝ)^P.bits)

def Planned (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) (T ε : ℝ) :=
  ∃ back : Bool, ∃ m ≤ P.steps, ∃ k ≤ P.nodes,
    Certain M e I T ε back m P.bits (left P.nodes k) (right P.nodes k)

/-- The grid and precision are chosen before the successful indices are known. -/
theorem plan (H : Run M e z) (hc : Controlled M e z T b L)
    {P : Plan} (hp : Fits P M e T ε b L) :
    Planned P M e (pack (z 0) 0) T ε := by
  obtain ⟨s,hs,hs',h₁,h₂⟩ := hc.target
  obtain ⟨back,m,u,hm,hu,he⟩ := locate (width_pos M e) hs'
  obtain ⟨k,hk,hl,hr,hw,hi⟩ := neighbours hu hp.pos hp.fine.small
  have ha : refocus M e z (center (width M e) back m) u = globe M e z s := by
    rw [refocus,he]
  rw [←ha] at hs h₁ h₂
  refine ⟨back,m,by exact_mod_cast hm.trans hp.far,k,hk,?_⟩
  intro A B hA hB
  exact uniform_bracket H hp.fine h₁ h₂ hs hl hr hw hi
    (hA.accurate H ((edge_left _ _).trans hi))
    (hB.accurate H ((edge_right _ _).trans hi))

/-- Count both endpoints from scratch for each candidate. -/
def Plan.trials (P : Plan) := 2*(P.steps+1)*(P.nodes+1)
def Plan.cost (P : Plan) := P.trials * 2 * ((P.steps+1) * tightTerms P.bits (P.steps+1))

lemma cost_le {P : Plan} (hm : m ≤ P.steps) :
    (m+1) * tightTerms P.bits (m+1) ≤ (P.steps+1) * tightTerms P.bits (P.steps+1) := by
  unfold tightTerms
  exact Nat.mul_le_mul (by omega) (by omega)

end Horizon

end ThreeBody.Space
