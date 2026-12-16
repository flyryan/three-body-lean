module

public import ThreeBody.SpatialWeighedCount

/-! # Full motions matching the selected measurements with prescribed masses -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}

variable {r₀ : Prior}

def fits (r₀ : Prior) (X Y : Trial t) : Prop :=
  Y.mass=X.mass ∧ r₀.compatible Y ∧
    r₀.reads (Parameters.signal X) (Parameters.signal Y)

def covered (X : Trial t) (r₀ : Prior) (q : ℕ) : Prop :=
  ∃ S : Finset (Trial t), S.card≤q ∧ (∀ Y∈S, fits r₀ X Y) ∧
    ∀ Y, fits r₀ X Y → ∃ Z∈S, same X.mass Z Y

/-- The reference and all rivals have a binary collision at the stated
date. The mass list includes gravity. No colliding pair is prescribed.
The comparison allows only frame changes and permutations preserving the
mass labels. Each representative is a genuine matching motion. -/
theorem enough (hx : r₀.compatible X) : covered X r₀ (limit r₀) := by
  classical
  have hw : ∀ k : Label, ∃ Y, fits r₀ X Y ∧
      ((∃ Z, fits r₀ X Z ∧ label X.mass r₀ Z k) → label X.mass r₀ Y k) := by
    intro k
    by_cases h : ∃ Z, fits r₀ X Z ∧ label X.mass r₀ Z k
    · obtain ⟨Z,hz,hl⟩ := h
      exact ⟨Z,hz,fun _ => hl⟩
    exact ⟨X,⟨rfl,hx,fun _ _ => rfl⟩,fun he => (h he).elim⟩
  choose f hf using hw
  refine ⟨(options r₀).image f,Finset.card_image_le.trans (options_count _).le,?_,?_⟩
  · intro Y hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hf k).1
  intro Y hy
  obtain ⟨k,hk,hl⟩ := labeled hy.1 hy.2.1
  obtain ⟨hu,hv⟩ := hf k
  refine ⟨f k, Finset.mem_image_of_mem f hk,one hu.1 hy.1 hu.2.1 hy.2.1
    (hv ⟨Y,hy,hl⟩) hl ?_⟩
  intro n hn
  exact (hu.2.2 n hn).symm.trans (hy.2.2 n hn)

theorem six (hx : X.hit) : covered X ⟨none,none⟩ 24 := by
  have he : limit ⟨none,none⟩=24 := by simp [limit]
  rw [←he]
  exact enough ⟨hx,by simp [Prior.holds]⟩

theorem five (hx : X.hit) : covered X ⟨some X.energy,none⟩ 12 := by
  have he : limit ⟨some X.energy,none⟩=12 := by simp [limit]
  rw [←he]
  exact enough ⟨hx,by simp [Prior.holds]⟩

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
