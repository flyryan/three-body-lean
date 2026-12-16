module

public import ThreeBody.SpatialMassBandBounds

/-! # The physical classification from the minimum up to a fixed rational upper limit -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

/-- At the critical heavy ratio the unique critical share has order eighteen.
At each larger ratio through cap, a closed interval gives exactly the order-eighteen splits.
Both endpoints move strictly outward, with explicit bounds. -/
structure Diagram (D X : ℝ) : Prop where
  special : Optimal D X
  nonempty : D<cap
  longer : ∀ q, D<q → q≤cap → ∃ s t, Window q s t ∧
    s<X ∧ X<t ∧ 11*(t-s)^2≤2*(q-D) ∧
    (∀ M, ratio (heaviest M)=q →
      (price M 16 ↔ fractionOf M<s ∨ t<fractionOf M) ∧
      (price M 18 ↔ s≤fractionOf M ∧ fractionOf M≤t)) ∧
    ∀ r u v, q<r → Window r u v →
      u<s ∧ t<v ∧ 11*(s-u)^2≤2*(r-q) ∧ 11*(v-t)^2≤2*(r-q)

theorem diagram : ∃ D X, Diagram D X := by
  obtain ⟨k,h⟩ := best
  refine ⟨_,_,h.optimal,cap_range h,?_⟩
  intro q hp hq
  obtain ⟨s,t,g,h₁,h₂⟩ := window h hp hq
  refine ⟨s,t,g,h₁,h₂,g.width h,fun _ => g.physical,?_⟩
  intro r u v he j
  obtain ⟨a,b⟩ := g.grows j he
  exact ⟨a,b,g.motion j he⟩

theorem Window.around (g : Window q s t) (h : Optimal r x) :
    r<q ∧ s<x ∧ x<t ∧ 11*(t-s)^2≤2*(q-r) := by
  obtain ⟨k,hk⟩ := best
  obtain ⟨rfl,rfl⟩ := h.unique hk.optimal
  obtain ⟨a,b⟩ := g.center hk
  exact ⟨g.above hk,a,b,g.width hk⟩

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
