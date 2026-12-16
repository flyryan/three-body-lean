module

public import ThreeBody.SpatialPrefixRange

/-! # A union of at most 240 closed intervals including the singleton cases -/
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

open Continuum Turning

variable {α β : Type} {m : ℕ}

/-- Push a finite bound through a partially defined function. -/
lemma collect [Nonempty β] {A : α → Prop} {B : β → Prop} (h : Limits A m)
    (link : α → β → Prop) (hex : ∀ y, B y → ∃ x, A x ∧ link x y)
    (hinj : ∀ x y z, link x y → link x z → y=z) : Limits B m := by
  classical
  have hh : ∀ x, ∃ y, (∃ z, link x z) → link x y := by
    intro x
    by_cases he : ∃ z, link x z
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun hc => (he hc).elim⟩
  choose f hf using hh
  apply h.fold le_rfl f
  intro y hy
  obtain ⟨x,hx,hl⟩ := hex y hy
  exact ⟨x,hx,hinj x _ _ (hf x ⟨_,hl⟩) hl⟩

lemma base_same (hr : Rel i j) (hz : i.z=0) : baseY i=baseY j := by
  have hr' : Rel (setY i 0) (setY j 0) :=
    ⟨⟨hr.size,hr.cusp,hr.radial,hr.speed,hr.signed,hr.total,hr.single,
      hr.mix,hr.cosine,hr.split⟩,by simp [setY]⟩
  have hz' := sq_eq_zero_iff.mp (show j.z^2=0 by rw [←hr.cosine,hz];norm_num)
  apply Aligned.sixteen _ hr'
  simpa only [Aligned,setY,hz,hz',neg_zero,true_and,and_true] using
    sq_eq_sq_iff_eq_or_eq_neg.mp hr.split

lemma ends_eq (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hs : key i=key j) : ends n i=ends n j := by
  have hr := rel hi hj (congrArg Prod.fst hs)
  by_cases hf : Free n i
  · rw [ends_free hf,ends_free (hr.free hf),base_same hr hf.1,
      rate,rate,hr.cusp,hr.single,hr.speed,hr.radial]
  have hf' := mt (rel hj hi (congrArg Prod.fst hs.symm)).free hf
  have he : i.c16=j.c16 := complete hi hj hf hs 16 le_rfl
  simp [ends,hf,hf',he]

def segment (J : Coeff) (n : ℕ) (u : ℝ × ℝ) : Prop :=
  ∃ i, MatchAt J n i ∧ ends n i=u

/-- At most 240 closed intervals, including singletons. Every interval
has a physical witness and no spurious interval need be retained. -/
theorem segments : ∃ S : Finset (ℝ × ℝ), S.card≤240 ∧ ∀ u, u∈S ↔ segment J n u := by
  classical
  have h : Limits (segment J n) 240 := by
    refine collect (keys (J:=J) (n:=n))
      (fun a u => ∃ i, MatchAt J n i ∧ key i=a ∧ ends n i=u) ?_ ?_
    · rintro u ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,i,hi,rfl,rfl⟩
    rintro a u v ⟨i,hi,rfl,rfl⟩ ⟨j,hj,he,rfl⟩
    exact ends_eq hi hj he.symm
  obtain ⟨s,hs,hc⟩ := h
  exact ⟨s.filter (segment J n),(Finset.card_filter_le _ _).trans hs,
    fun u => Finset.mem_filter.trans ⟨And.right,fun hu => ⟨hc _ hu,hu⟩⟩⟩

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
