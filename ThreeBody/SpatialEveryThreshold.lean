module

public import ThreeBody.SpatialEveryConservation

/-! # Even derivatives through order thirteen have the same axial mass-ratio boundary -/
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

/-- Identification from a given number of derivatives in the signed
cube-root clock. The candidate is required to exist at the contact date. -/
def DeterminesAt (n : ℕ) (M : Masses) (P V : Triple3) (D : Set ℝ)
    (f : ℝ → Triple3) (t : ℝ) : Prop :=
  ∀ {N : Masses} {Q W : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
    MaximalFlight N Q W F g →
    ((t∈F ∧ Jet n (inertiaAt M f) t (inertiaAt N g) t) ↔ SameOrbit M N P V Q W D F f g)

lemma DeterminesAt.of_imp (H : MaximalFlight M P V D f) (ht : t∈D)
    (h : ∀ {N : Masses} {Q W : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
      MaximalFlight N Q W F g → t∈F → Jet n (inertiaAt M f) t (inertiaAt N g) t →
      SameOrbit M N P V Q W D F f g) : DeterminesAt n M P V D f t := by
  intro N Q W F g K
  exact ⟨fun hi => h K hi.1 hi.2,fun hi =>
    chart_record (hi.start.record H K (regular_launch H) (regular_launch K)) H ht n⟩

lemma DeterminesAt.raise {m : ℕ} (h : DeterminesAt n M P V D f t)
    (H : MaximalFlight M P V D f) (ht : t∈D) (hn : n≤m) : DeterminesAt m M P V D f t := by
  apply DeterminesAt.of_imp H ht
  intro N Q W F g K hu hj
  exact (h K).mp ⟨hu,hj.mono hn⟩

lemma AxialEvent.thirteen (j : AxialEvent M P V D f t d) (H : MaximalFlight M P V D f) :
    DeterminesAt 13 M P V D f t := by
  apply DeterminesAt.of_imp H j.here
  intro N Q W F g K ht hh
  exact (j.orbit H K).mp ⟨ht,((j.jet_iff_nine H K ht).mp hh).eight⟩

namespace Ambiguous

lemma Example.nine (k : Example M N P V Q W D F f g t w) :
    Nine (inertiaAt M f) t (inertiaAt N g) t := by
  have h := k.sight
  rw [←k.energy] at h
  exact k.same.spin_free k.axial.toSight h k.one k.two k.spin.1 k.spin.2

theorem Example.jet (k : Example M N P V Q W D F f g t w) :
    Jet 13 (inertiaAt M f) t (inertiaAt N g) t :=
  (k.axial.jet_iff_nine k.one k.two k.sight.here).mpr k.nine

theorem Example.fails (k : Example M N P V Q W D F f g t w) (hn : n≤13) :
    ¬DeterminesAt n M P V D f t :=
  fun h => k.distinct ((h k.two).mp ⟨k.sight.here,k.jet.mono hn⟩)

def UniformOrder (q : ℝ) (n : ℕ) : Prop :=
  ∀ {M : Masses} {P V : Triple3} {D : Set ℝ} {f : ℝ → Triple3} {t : ℝ} {d : E},
    ratioOf M=q → MaximalFlight M P V D f → Eligible M P V D f t d →
    DeterminesAt n M P V D f t

theorem thirteen_iff {q : ℝ} (hq : 0 < q) : UniformOrder q 13 ↔ q≤threshold := by
  constructor
  · intro h
    by_contra! hab
    obtain ⟨M,N,hm,_,_,_,_,hh⟩ := beyond hab
    obtain ⟨t,P,V,Q,W,D,F,f,g,w,k⟩ := hh.exists
    exact k.fails le_rfl (h hm k.one k.axial)
  intro h M P V D f t d hm H j
  have hs := (boundary hq).mpr h
  intro N Q W F g K
  exact (j.event (Or.inl (hm.symm ▸ hs))).thirteen H K

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
