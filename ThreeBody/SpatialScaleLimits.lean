module

public import ThreeBody.SpatialScaleDisagree
public import ThreeBody.SpatialSideCompare

/-! # A false inference outside the identifiable class -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

lemma same_spread (h : Sides.distances P = Sides.distances Q) (M : Masses) :
    M.spread P=M.spread Q := by
  simp only [Sides.distances,Prod.mk.injEq] at h
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  rw [norm_sub_rev P.2.2 P.1,norm_sub_rev Q.2.2 Q.1,h.1,h.2.1,h.2.2]

lemma history_record (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hh : Sides.History D F f g) : Signal.SameRecord M M D F f g := by
  refine Signal.from_samples H K (regular_launch H) (regular_launch K)
    ⟨H.flight.origin,K.flight.origin⟩ ?_
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds H.flight.origin)] with t ht
  exact same_spread (hh.2 t ht) M

namespace Example

/-- Three distinct masses. No nontrivial relabelling can preserve them. -/
def triangle : Launch :=
  ⟨(1,2,3),1,((1,0,0),(0,1,0),(0,0,1)),((0,1,-1),(-1,0,1),(1,-1,0))⟩

def otherTurn : Launch :=
  { triangle with rates := ((0,-1,1),(1,0,-1),(-1,1,0)) }

lemma triangle_valid : triangle.valid := by decide +kernel
lemma turn_valid : otherTurn.valid := triangle_valid

set_option maxRecDepth 4096 in
theorem turn_distinct : run triangle otherTurn=.distinct := by decide +kernel

set_option maxRecDepth 4096 in
lemma turn_sides :
    Exact.result triangle.sites triangle.rates otherTurn.sites otherTurn.rates=none := by
  decide +kernel

/-- A negative answer for the equivalence test can coexist with agreement
of the whole size graph, and even of all three labelled distance graphs. -/
theorem limitation :
    ∃ D f F g, MaximalFlight (triangle.physical triangle_valid)
      triangle.position triangle.velocity D f ∧
      MaximalFlight (otherTurn.physical turn_valid) otherTurn.position otherTurn.velocity F g ∧
      run triangle otherTurn=.distinct ∧
      Sides.History D F f g ∧ Signal.SameRecord (triangle.physical triangle_valid)
        (otherTurn.physical turn_valid) D F f g ∧
      ¬SameOrbit (triangle.physical triangle_valid) (otherTurn.physical turn_valid)
        triangle.position triangle.velocity otherTurn.position otherTurn.velocity D F f g := by
  obtain ⟨D,f,H⟩ := spatial (triangle.physical triangle_valid) triangle.position triangle.velocity (Launch.ordinary triangle_valid)
  obtain ⟨F,g,K⟩ := spatial (otherTurn.physical turn_valid) otherTurn.position otherTurn.velocity (Launch.ordinary turn_valid)
  have hh : Sides.History D F f g :=
    (Exact.complete H K triangle_valid.2.2.2.2 turn_valid.2.2.2.2).mp turn_sides
  exact ⟨D,f,F,g,H,K,turn_distinct,hh,history_record H K hh,
    fun he => (rejected triangle_valid turn_valid).mp turn_distinct he.start⟩

end Example

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
