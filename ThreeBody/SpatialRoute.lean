module

public import ThreeBody.SpatialGrid
public import ThreeBody.SpaceTightChain

/-! # The final probe on a chain of rounded series centers -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

variable {l r : ℚ} {a₀ : ℕ → Sphere} {m bits : ℕ} {angles : ℕ → ℝ}

variable {back : Bool}

def route (back : Bool) (m : ℕ) (u : ℝ) (i : ℕ) :=
  if i < m then turn back else u

lemma route_small (back : Bool) (m : ℕ) (hu : |u| ≤ 1/2) (i : ℕ) :
    |route back m u i| ≤ 1/2 := by
  rw [route]
  split
  · exact (turn_size _).le
  exact hu

lemma through (δ : ℝ) (back : Bool) (u : ℝ) (hj : j ≤ m) :
    elapsed δ (route back m u) j = center δ back j := by
  unfold center
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [elapsed,elapsed,ih (by omega),route,ite_eq_left (show j < m from hj)]

lemma route_time (δ : ℝ) (back : Bool) (m : ℕ) (u : ℝ) :
    elapsed δ (route back m u) (m+1) = center δ back m + expanded δ u := by
  rw [elapsed,through _ _ _ le_rfl,route,ite_eq_right (lt_irrefl _)]

/-- A finite computation with a rounding allowance after each evaluation.
Each final endpoint may use its own trajectory of approximate states. -/
def Probe (M : Masses) (e : ℝ) (A : Sphere) (back : Bool) (m bits : ℕ)
    (u : ℝ) (B : Sphere) : Prop :=
  ∃ Y, Rounded M e A (route back m u) Y (tightTerms bits (m+1)) (m+1) ∧ Y (m+1) = B

def endpoint (M : Masses) (e : ℝ) (A : Sphere) (back : Bool) (m bits : ℕ) (u : ℝ) :=
  chain M e (tightTerms bits (m+1)) (route back m u) A (m+1)

lemma endpoint_valid (M : Masses) (e : ℝ) (A : Sphere) (back : Bool) (m bits : ℕ) (u : ℝ) :
    Probe M e A back m bits u (endpoint M e A back m bits u) :=
  ⟨_,exact_chain _ _ _ _ _ _,rfl⟩

def frame (M : Masses) (e : ℝ) (z : ℝ → Phase) (back : Bool) (m : ℕ) :=
  refocus M e z (center (width M e) back m)

theorem Probe.accurate (ha : Probe M e (pack (z 0) 0) back m bits u B)
    (H : Run M e z) (hu : |u| ≤ 1/2) :
    ‖frame M e z back m u - B‖ ≤ (1/2:ℝ)^bits := by
  obtain ⟨Y,hy,rfl⟩ := ha
  have h := tight_budget H (fun i _ => route_small back m hu i) hy le_rfl
  rw [route_time] at h
  exact h.le

theorem result (H : Run M e z)
    (ha : Probe M e (pack (z 0) 0) back m bits l A)
    (hb : Probe M e (pack (z 0) 0) back m bits r B)
    (C : Bracket T ε ((1/2:ℝ)^bits) l r A B) :
    T ∈ lifetime M e z ∧ ‖orbit M e z T - projected M A‖ < ε :=
  C.sound (s := center (width M e) back m) H
    (ha.accurate H ((edge_left _ _).trans C.inside))
    (hb.accurate H ((edge_right _ _).trans C.inside))

end Steps

end ThreeBody.Space
