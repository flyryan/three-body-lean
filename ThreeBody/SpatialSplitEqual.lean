module

public import ThreeBody.SpatialSplitFifteen
public import ThreeBody.SpatialFourthUniversal

/-! # Sharp energy and orbit orders at fixed equal-partner contacts -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.PairEnergy

/-- Does the size record by itself determine the initial data and
whole maximal orbit at the known masses and gravity? -/
def OrbitOrder (M : Masses) (n : ℕ) : Prop :=
  ∀ {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ},
    MaximalFlight M P V D f → MaximalFlight M Q W F g →
    t∈D → lengthAt f t=0 →
    ((t∈F ∧ Jet n (inertiaAt M f) t (inertiaAt M g) t) ↔ FixedOrbit M P V Q W D F f g)

/-- The colliding partners in the measured motion have equal mass.
No identity of the colliding pair is required on the rival. -/
theorem orbit_sharp (same : M.m₂=M.m₃) :
    OrbitOrder M n ↔ 16 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨x,y,d,w,hs⟩ := Fork.sixteen_sharp M 0
    obtain ⟨t,P,V,D,f,Q,W,F,g,j,k,hj,hk,_⟩ := hs.exists
    have ho := (h j.maximal k.maximal j.sight.here j.sight.zero).mp
      ⟨k.sight.here,hj.mono (by omega)⟩
    exact hk (chart_record (ho.record j.maximal k.maximal) j.maximal j.sight.here 16).2
  intro hn P V Q W D F f g t H K ht hc
  refine ⟨fun h => ?_,fun h => chart_record (h.record H K) H ht n⟩
  have he := (h.2.mono (by omega : 14≤n)).equal_pair_energy H K ht h.1 hc same
  exact (sixteen_orbit H K he.symm ht ((labels_split f t).mpr (Or.inl hc))).mp
    ⟨h.1,h.2.mono hn⟩

/-- The energy threshold and the orbit threshold for the same masses. -/
theorem both (same : M.m₂=M.m₃) (n : ℕ) :
    (Sufficient M n ↔ 14≤n ∨ (12≤n ∧ M.m₁≤11*(M.m₂+M.m₃))) ∧
    (OrbitOrder M n ↔ 16≤n) :=
  ⟨sharp same,orbit_sharp same⟩

end ContactSeries.PairEnergy
end ThreeBody.Space.Tidal.LongRange.Impact
