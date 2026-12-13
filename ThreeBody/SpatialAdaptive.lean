module

public import ThreeBody.SpatialRoute

/-! # A test for a requested physical time using only short steps -/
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

/-- True if the two end computations give a decisive result. -/
def Accept (M : Masses) (e : ℝ) (A : Sphere) (T ε : ℝ) (back : Bool) (m bits : ℕ)
    (l r : ℚ) := Bracket T ε ((1/2:ℝ)^bits) l r
      (endpoint M e A back m bits l) (endpoint M e A back m bits r)

/-- Fix the step count and the last two rational arguments. All sufficiently
accurate endpoint computations pass, independently of their rounding. -/
theorem all_roundings (H : Run M e z) (ht : T ∈ lifetime M e z) (hε : 0 < ε) :
    ∃ back : Bool, ∃ m : ℕ, ∃ l r : ℚ, ∀ᶠ bits : ℕ in atTop, ∀ A B : Sphere,
      Probe M e (pack (z 0) 0) back m bits l A →
      Probe M e (pack (z 0) 0) back m bits r B →
      Bracket T ε ((1/2:ℝ)^bits) l r A B := by
  obtain ⟨back,m,u,hu,he⟩ := cover_flight H ht
  obtain ⟨l,r,_,_,hi,h⟩ := robust (H.window _) hu he hε
  refine ⟨back,m,l,r,?_⟩
  filter_upwards [h] with n hn
  exact fun A B ha hb => hn A B (ha.accurate H ((edge_left _ _).trans hi))
    (hb.accurate H ((edge_right _ _).trans hi))

theorem eventual_accept (H : Run M e z) (ht : T ∈ lifetime M e z) (hε : 0 < ε) :
    ∃ back : Bool, ∃ m : ℕ, ∃ l r : ℚ,
      ∀ᶠ bits : ℕ in atTop, Accept M e (pack (z 0) 0) T ε back m bits l r := by
  obtain ⟨back,m,l,r,h⟩ := all_roundings H ht hε
  exact ⟨back,m,l,r,h.mono (fun _ hh =>
    hh _ _ (endpoint_valid _ _ _ _ _ _ _) (endpoint_valid _ _ _ _ _ _ _))⟩

theorem accepted (H : Run M e z) (ha : Accept M e (pack (z 0) 0) T ε back m bits l r) :
    T ∈ lifetime M e z ∧
      ‖orbit M e z T - projected M (endpoint M e (pack (z 0) 0) back m bits l)‖ < ε :=
  result H (endpoint_valid _ _ _ _ _ _ _) (endpoint_valid _ _ _ _ _ _ _) ha

theorem accept_iff (H : Run M e z) (hε : 0 < ε) :
    T ∈ lifetime M e z ↔ ∃ back m bits l r, Accept M e (pack (z 0) 0) T ε back m bits l r := by
  constructor
  · intro ht
    obtain ⟨back,m,l,r,h⟩ := eventual_accept H ht hε
    obtain ⟨n,hn⟩ := h.exists
    exact ⟨back,m,n,l,r,hn⟩
  rintro ⟨back,m,n,l,r,h⟩
  exact (accepted H h).1

variable {X V : Triple3} {f : ℝ → Triple3} {D : Set ℝ} {i : Choices}

def starting (M : Masses) (X V : Triple3) (i : Choices) :=
  pack (prepare M X V i) 0

def estimate (M : Masses) (X V : Triple3) (i : Choices) (T : ℝ)
    (back : Bool) (m bits : ℕ) (l : ℚ) :=
  restoreAt M X V T (projected M
    (endpoint M (M.energyOf X V) (starting M X V i) back m bits l))

theorem physical (H : MaximalFlight M X V D f) (hi : Covers i X)
    (ha : Accept M (M.energyOf X V) (starting M X V i) T ε back m bits l r) :
    T ∈ D ∧ ‖f T - estimate M X V i T back m bits l‖ < ε := by
  obtain ⟨z,hz,h₀⟩ := (hi.ready M V).run
  have h := H.unique (hz.maximal hi.ordinary)
  rw [starting,←h₀] at ha
  obtain ⟨ht,he⟩ := accepted hz.motion ha
  have hT : T ∈ D := by rwa [h.1]
  refine ⟨hT,?_⟩
  rw [h.2 hT,estimate,starting,←h₀]
  change ‖restoreAt M X V T _ - restoreAt M X V T _‖ < ε
  rwa [restore_sub]

theorem physical_iff (H : MaximalFlight M X V D f) (hi : Covers i X) (hε : 0 < ε) :
    T ∈ D ↔ ∃ back m bits l r,
      Accept M (M.energyOf X V) (starting M X V i) T ε back m bits l r := by
  obtain ⟨z,hz,h₀⟩ := (hi.ready M V).run
  rw [(H.unique (hz.maximal hi.ordinary)).1,starting,←h₀]
  exact accept_iff hz.motion hε

end Steps

end ThreeBody.Space
