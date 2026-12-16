module

public import ThreeBody.SpatialTurningLabel

/-! # At most 120 orbits at every binary collision from order sixteen alone -/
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

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

open Turning
namespace Counts

variable {X Y : Trial t} {k₀ : ℕ}

/-- Each representative is itself a physical solution sharing the
observations. An alternative with different labels or a different
frame can be represented by the same element. -/
def Covered (X : Trial t) (n k : ℕ) :=
  ∃ s : Finset (Trial t), s.card ≤ k ∧ (∀ Y ∈ s, X.agrees Y n) ∧
    ∀ Y, X.agrees Y n → ∃ Z∈s, Z.same Y

theorem cover (hX : X.hit) (hn : 16≤n)
    (hk : Limits (Admitted (Sweep.readings X.size t)) k₀) : Covered X n k₀ := by
  classical
  obtain ⟨s,hs,hc⟩ := hk
  have hw : ∀ b : ℝ × ℝ × ℝ, ∃ Y, X.agrees Y n ∧
      ((∃ Z, X.agrees Z n ∧ label Z b) → label Y b) := by
    intro b
    by_cases h : ∃ Z, X.agrees Z n ∧ label Z b
    · obtain ⟨Z,hz,hf⟩ := h
      exact ⟨Z,hz,fun _ => hf⟩
    exact ⟨X,X.refl n,fun he => (h he).elim⟩
  choose f hf using hw
  refine ⟨s.image f,Finset.card_image_le.trans hs,?_,?_⟩
  · intro Y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hf b).1
  intro Y hy
  obtain ⟨b,hb⟩ := labeled (hy.hit (by omega) hX)
  have hm := hc b (included hy (by omega) hb)
  exact ⟨f b,Finset.mem_image_of_mem f hm,
    unique (hf b).1 hy hn ((hf b).2 ⟨Y,hy,hb⟩) hb⟩

/-- A uniform finite bound for every binary collision, including zero
slope. Neither the masses nor gravity, energy or angular momentum
are supplied. No genericity or nonzero angular factor is required. -/
theorem all_contacts (hX : X.hit) : Covered X 16 120 := cover hX le_rfl list

theorem smaller (hX : X.hit) (he : Sweep.readings X.size t 8=0) :
    Covered X 16 (if Sweep.readings X.size t 10=0 then 24 else 60) :=
  cover hX le_rfl (zero_shift he)

/-- Flight-level statement with no prescribed ordering of the three
masses or identity of the pair. -/
theorem finite_orbits (H : MaximalFlight M P V D f)
    (ht : t∈D) (h : ¬Sundman.ordinary (f t)) :
    ∃ s : Finset (Trial t), s.card ≤ 120 ∧
      (∀ x ∈ s, Jet 16 (inertiaAt M f) t x.size t) ∧
      ∀ N Q W F g, MaximalFlight N Q W F g → t∈F →
        Jet 16 (inertiaAt M f) t (inertiaAt N g) t →
        ∃ x∈s, SameOrbit x.mass N x.start x.speed Q W x.life F x.path g := by
  obtain ⟨s,hs,he,ha⟩ := all_contacts (X:=⟨M,P,V,D,f,H,ht⟩) h
  exact ⟨s,hs,he,fun N Q W F g K hk hx => ha ⟨N,Q,W,F,g,K,hk⟩ hx⟩

end Counts
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
