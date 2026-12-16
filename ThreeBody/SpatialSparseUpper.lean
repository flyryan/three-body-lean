module

public import ThreeBody.SpatialSparseDetect

/-! # At most 480 actual orbits from nine fixed coefficients -/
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


namespace Sparse

open Counts Turning
variable {J : Coeff} {j : Data} {X Y Z : Trial t}
open Lift.Prefix Continuum

lemma first_sixteen (hi : Input J i) (hj : Input J j) (hs : tag i=tag j) :
    ∀ m≤16, i.coefficient m=j.coefficient m := by
  obtain ⟨hr,ha⟩ := match_geometry hi hj hs
  have equal (m : ℕ) (hm : m∈nine) :=
    ((input_iff hi.eight.possible).mp hi m hm).trans
      ((input_iff hj.eight.possible).mp hj m hm).symm
  intro m hm
  interval_cases m <;> try rfl
  all_goals try exact equal _ (by decide +kernel)
  · change i.c9=j.c9
    rw [Data.c9,Data.c9,hr.size,hr.total,hr.radial]
  · change i.c13=j.c13
    rw [Data.c13,Data.c13,hr.cusp,hr.single,hr.radial,hr.cosine]
    linear_combination 36/91*j.Λ*j.h*hr.mixed
  exact ha.fifteen hr

lemma unique_orbit {k : Tag} (hx : witnesses J X k) (hy : witnesses J Y k) : X.same Y := by
  obtain ⟨v,i,hv,hi,rfl⟩ := hx
  obtain ⟨w,j,hw,hj,he⟩ := hy
  have hg : X.agrees Y 16 := by
    apply (term_jet _ _ _ _ _).mpr
    intro m hm
    exact (hv.reads m (by omega)).trans
      ((first_sixteen hi hj he.symm m hm).trans (hw.reads m (by omega)).symm)
  have hs : signatureOf i=signatureOf j := congrArg (fun x => x.1.1) he.symm
  have hu := hi.eight.conservation
  rw [hs,hj.eight.conservation,hv.signed,hv.square,hw.signed,hw.square] at hu
  exact v.same_ratio w ⟨hg,congrArg Prod.fst hu,congrArg Prod.snd hu⟩
    (Counts.same_ratio hv hw hs)

/-- Actual representatives for all orbits matching the specified measurements.
Only the reference orbit needs to be known to have a collision. -/
def Covered (X : Trial t) (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ S : Finset (Trial t), S.card≤k ∧ (∀ Y∈S, meets A X Y) ∧
    ∀ Y, meets A X Y → ∃ Z∈S, Z.same Y

/-- Nine fixed coefficients suffice without any mass or invariant input. -/
theorem nine_enough (hx : X.hit) : Covered X nine 480 := by
  classical
  let J := Sweep.readings X.size t
  obtain ⟨s,hs,hc⟩ := tags (J:=J)
  have hw : ∀ b : Tag, ∃ Y, meets nine X Y ∧
      ((∃ Z, meets nine X Z ∧ witnesses J Z b) → witnesses J Y b) := by
    intro b
    by_cases h : ∃ Z, meets nine X Z ∧ witnesses J Z b
    · obtain ⟨Z,hz,hf⟩ := h
      exact ⟨Z,hz,fun _ => hf⟩
    exact ⟨X,fun _ _ => rfl,fun he => (h he).elim⟩
  choose f hf using hw
  refine ⟨s.image f,Finset.card_image_le.trans hs,?_,?_⟩
  · intro Y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hf b).1
  intro Y hy
  obtain ⟨b,hb⟩ := witness hx hy
  have hm : b∈s := by
    obtain ⟨_,i,_,hi,he⟩ := hb
    exact hc b ⟨i,hi,he⟩
  exact ⟨f b,Finset.mem_image_of_mem f hm,
    unique_orbit ((hf b).2 ⟨Y,hy,hb⟩) hb⟩

end Sparse
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
