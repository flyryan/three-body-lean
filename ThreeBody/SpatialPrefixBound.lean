module

public import ThreeBody.SpatialPrefixComplete

/-! # A finite list of complete orbits even at fourteen or fifteen except for one test -/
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

open Counts
namespace Prefix

variable {J : Coeff} {j : Data} {b : ℝ × ℝ × ℝ}
variable {X Y Z : Trial t}

def explains (J : Coeff) (n : ℕ) (X : Trial t) (k : KeyType) :=
  ∃ (v : X.View) (i : Data), Describes v i ∧ MatchAt J n i ∧ key i=k

lemma completion (hf : ¬Allows J n) {k : KeyType}
    (hx : explains J n X k) (hy : explains J n Y k) : X.same Y := by
  obtain ⟨v,i,hv,hi,rfl⟩ := hx
  obtain ⟨w,j,hw,hj,he⟩ := hy
  have hg : X.agrees Y 16 := by
    apply (term_jet _ _ _ _ _).mpr
    intro m hm
    exact (hv.reads m (by omega)).trans ((complete hi hj (fun h => hf ⟨i,hi,h⟩)
      he.symm m hm).trans (hw.reads m (by omega)).symm)
  have hs : signatureOf i=signatureOf j := congrArg Prod.fst he.symm
  have hu := hi.eight.conservation
  rw [hs,hj.eight.conservation,hv.signed,hv.square,hw.signed,hw.square] at hu
  exact v.same_ratio w ⟨hg,congrArg Prod.fst hu,congrArg Prod.snd hu⟩
    (Counts.same_ratio hv hw hs)

lemma explain (hX : X.hit) (hl : 14≤n) (hu : n≤15) (h : X.agrees Y n) :
    ∃ k, explains (Sweep.readings X.size t) n Y k := by
  obtain ⟨v⟩ := Y.view (h.hit (by omega) hX)
  obtain ⟨i,hi⟩ := describe v
  refine ⟨_,v,i,hi,⟨hl,hu,hi.possible,?_⟩,rfl⟩
  intro m hm
  exact (hi.reads m (by omega)).symm.trans (((term_jet _ _ _ _ _).mp h m hm).symm)

/-- At the observation time of the given motion, without any extra
invariant, label, mass or nonzero-slope assumption on the alternatives. -/
theorem bounded (hX : X.hit) (hl : 14≤n) (hu : n≤15)
    (hf : ¬Allows (Sweep.readings X.size t) n) : Covered X n 240 := by
  classical
  let J := Sweep.readings X.size t
  obtain ⟨s,hs,hc⟩ := keys (J:=J) (n:=n)
  have hw : ∀ b : KeyType, ∃ Y, X.agrees Y n ∧
      ((∃ Z, X.agrees Z n ∧ explains J n Z b) → explains J n Y b) := by
    intro b
    by_cases h : ∃ Z, X.agrees Z n ∧ explains J n Z b
    · obtain ⟨Z,hz,hf⟩ := h
      exact ⟨Z,hz,fun _ => hf⟩
    exact ⟨X,X.refl n,fun he => (h he).elim⟩
  choose f hf' using hw
  refine ⟨s.image f,Finset.card_image_le.trans hs,?_,?_⟩
  · intro Y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hf' b).1
  intro Y hy
  obtain ⟨b,hb⟩ := explain hX hl hu hy
  have hm : b∈s := by
    obtain ⟨_,i,_,hi,he⟩ := hb
    exact hc b ⟨i,hi,he⟩
  exact ⟨f b,Finset.mem_image_of_mem f hm,
    completion hf ((hf' b).2 ⟨Y,hy,hb⟩) hb⟩

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
