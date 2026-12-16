module

public import ThreeBody.SpatialFourthOptimal
public import ThreeBody.SpaceFlyoutCoulombImpactSharpOrders

/-! # Exact uniform order for each fixed mass triple and every centered energy -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


theorem fifteen_orbit (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (j : Sight M (M.energyOf P V) D f t d)
    (hn : ¬LastTie M (jacobi M f t) (deriv (jacobi M f) t) d) :
    (t∈F ∧ Jet 15 (inertiaAt M f) t (inertiaAt M g) t) ↔ FixedOrbit M P V Q W D F f g := by
  refine ⟨fun h => ?_,fun h => chart_record (h.record H K) H j.here 15⟩
  exact (history_start H (from_fifteen H K (regular_launch H) (regular_launch K)
    he j h.1 hn h.2)).orbit H K

/-- A single observation order, required to work at every collision
for the given masses, gravity and energy. -/
def FixedOrder (M : Masses) (e : ℝ) (n : ℕ) : Prop :=
  ∀ {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ},
    MaximalFlight M P V D f → MaximalFlight M Q W F g →
    M.energyOf P V=e → M.energyOf Q W=e → t∈D → ¬Sundman.ordinary (f t) →
    ((t∈F ∧ Jet n (inertiaAt M f) t (inertiaAt M g) t) ↔ FixedOrbit M P V Q W D F f g)

theorem fixed_iff (M : Masses) (e : ℝ) (n : ℕ) : FixedOrder M e n ↔ 16 ≤ n := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨x,y,d,w,hs⟩ := Fork.sixteen_sharp M e
    obtain ⟨t,P,V,D,f,Q,W,F,g,j,k,hj,hk,_⟩ := hs.exists
    have hc := (labels_split f t).mpr (Or.inl j.sight.zero)
    have ho := (h j.maximal k.maximal j.total k.total j.sight.here hc).mp
      ⟨k.sight.here,hj.mono (by omega)⟩
    exact hk (chart_record (ho.record j.maximal k.maximal) j.maximal j.sight.here 16).2
  intro hn P V Q W D F f g t H K hp hq ht hc
  refine ⟨fun h => ?_,fun h => chart_record (h.record H K) H ht n⟩
  exact (sixteen_orbit H K (hq.trans hp.symm) ht hc).mp ⟨h.1,h.2.mono hn⟩

theorem fixed_minimum (M : Masses) (e : ℝ) :
    IsLeast {n : ℕ | FixedOrder M e n} 16 :=
  ⟨(fixed_iff M e 16).mpr le_rfl,fun n hn => (fixed_iff M e n).mp hn⟩

end ThreeBody.Space.Tidal.LongRange.Impact
