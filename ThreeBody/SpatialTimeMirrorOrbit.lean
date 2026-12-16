module

public import ThreeBody.SpatialTimeMirrorThree

/-! # A fixed change of reference frame for the full reversed orbit -/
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


namespace Mirror
open Resolution

open Ejection.Frame (send)

/-- A single permutation preserving masses, orthogonal map, translation
and constant velocity work over the entire lifespan. -/
def Reversible (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) (s : ℝ) :=
  ∃ k : Naming, k.body M=M ∧ ∃ (O : E ≃ₗᵢ[ℝ] E) (x y : E), ∀ t∈D,
    2*s-t∈D ∧ shiftBy (x+t • y) (send O.toLinearIsometry (f t))=k.apply (f (2*s-t))

lemma Reversible.trace (hr : Reversible M D f s) : SymmetricTrace D (inertiaAt M f) s := by
  obtain ⟨k,hk,O,x,y,h⟩ := hr
  intro t ht
  obtain ⟨hs,he⟩ := h t ht
  have hh := k.spread M (f (2*s-t))
  rw [hk,←he,shift_spread,Ejection.Frame.spread] at hh
  exact ⟨hs,hh⟩

namespace Window
variable {h : ℝ → Triple3} {A B : Set ℝ}
  {Q₀ V₀ : Triple3}
variable (j : Window M D f s e r P V Q W A B g h)
include j
theorem orbit (H : MaximalFlight M Q₀ V₀ D f) (he : M.energyOf Q₀ V₀=e)
    (hs : s∈D) (hc : ¬Sundman.ordinary (f s))
    (ht : Test (inertiaAt M f) s) :
    FixedOrbit M P V Q W A B g h := by
  obtain ⟨ha,hh⟩ := j.past r (by simpa using hs)
  obtain ⟨hb,_⟩ := j.future r (by simpa using hs)
  have hh' : g r=f s := by simpa using hh
  exact (sixteen_orbit j.first j.second (j.energy'.trans j.energy.symm) ha
    (by rwa [hh'])).mp
    ⟨hb,(j.comparison H he hs _).mpr (odd_rows H hs hc ht)⟩

theorem all_odd (H : MaximalFlight M Q₀ V₀ D f) (he : M.energyOf Q₀ V₀=e)
    (hs : s∈D) (ho : FixedOrbit M P V Q W A B g h) :
    EvenRows (inertiaAt M f) s := by
  have ha := (j.past r (by simpa using hs)).1
  intro n hn
  exact (j.comparison H he hs _).mp
    (chart_record (ho.record j.first j.second) j.first ha n).2 n le_rfl hn

theorem reverse (H : MaximalFlight M Q₀ V₀ D f) (he : M.energyOf Q₀ V₀=e)
    (hs : s∈D) (ho : FixedOrbit M P V Q W A B g h) : Reversible M D f s := by
  have ht := even_lifetime H hs (j.all_odd H he hs ho)
  obtain ⟨k,hk,_,O,x,y,_,_,hm⟩ := ho
  refine ⟨k,hk,O,x+(r-s) • y,y,?_⟩
  intro t hu
  have hv := (ht t hu).1
  refine ⟨hv,?_⟩
  have h₀ : t+(r-s)+s-r=t := by ring
  have h₁ : s+r-(t+(r-s))=2*s-t := by ring
  obtain ⟨ha,hg⟩ := j.past (t+(r-s)) (by rwa [h₀])
  obtain ⟨_,hh⟩ := j.future (t+(r-s)) (by rwa [h₁])
  rw [h₀] at hg
  rw [h₁] at hh
  have hf := hm _ ha
  rw [hg,Naming.act,hh,add_comm t (r-s),add_smul,←add_assoc] at hf
  exact hf

end Window

end Mirror
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
