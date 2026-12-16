module

public import ThreeBody.SpatialTurningKey

/-! # At most 120 triples of physical parameters -/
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

variable {J : Coeff} {j : Data} {X Y Z : Trial t}

/-- Eighth order leaves two possible signs for the inner energy
parameter. The polynomial bound controls each of the branches. -/
theorem list : Limits (Admitted J) 120 := by
  by_cases ha : ∃ i, Reads J i
  · have hl := known ha
    obtain ⟨i,hi⟩ := ha
    obtain ⟨s,hs,he⟩ := at_most_sixty hl i.a
    obtain ⟨u,hu,ht⟩ := at_most_sixty hl (-i.a)
    refine ⟨s ∪ u,Finset.card_union_le s u |>.trans (by omega),?_⟩
    rintro b ⟨j,hj,rfl⟩
    rw [Finset.mem_union]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.shift.symm.trans hi.shift) with hx|hx
    · refine Or.inl (he _ ⟨hx,?_⟩)
      rw [←hx]
      exact hj.candidate
    refine Or.inr (ht _ ⟨hx,?_⟩)
    rw [←hx]
    exact hj.candidate
  refine ⟨∅,by simp,?_⟩
  rintro _ ⟨i,hi,_⟩
  exact (ha ⟨i,hi⟩).elim

/-- If the measured eighth coefficient vanishes, the two branches
coincide. If the quadratic angular moment vanishes too we can use the
smaller degree bound for that case. -/
theorem zero_shift (he : J 8=0) :
    Limits (Admitted J) (if J 10=0 then 24 else 60) := by
  by_cases ha : ∃ i, Reads J i
  · have hl := known ha
    have hb : Limits (fun v : ℝ × ℝ => Key J 0 v.1 v.2)
        (if J 10=0 then 24 else 60) := by
      split
      next hm =>
        have hc : Sweep.moment J 0=0 := by simp [Sweep.moment,hm]
        unfold Key
        rw [hc]
        exact Turning.vanishing_quadrupole hl _ _ _ _
      exact Turning.strengths hl _ _ _ _ _
    refine hb.fold le_rfl (fun v => (0,v)) ?_
    rintro _ ⟨i,hi,rfl⟩
    have h₀ := hi.shift
    rw [he,mul_zero,zero_div] at h₀
    have hi₀ : i.a=0 := by nlinarith
    refine ⟨(i.g,i.h),?_,?_⟩
    · rw [←hi₀];exact hi.candidate
    simp [signatureOf,hi₀]
  refine ⟨∅,by simp,?_⟩
  rintro _ ⟨i,hi,_⟩
  exact (ha ⟨i,hi⟩).elim

def conservation (J : Coeff) (b : ℝ × ℝ × ℝ) :=
  let V₀ := offset J b.1+b.2.1
  (5*J 4*b.1/9 + J 0*V₀/2-J 0*b.2.1,(J 0)^2*(V₀-(Sweep.radial J)^2))

lemma Reads.conservation (h : Reads J i) :
    Counts.conservation J (signatureOf i)=(energy i,spin i) := by
  simp only [Counts.conservation,signatureOf,h.offset,sub_add_cancel,h.radial,h.cusp,h.size,
    energy,spin]

end Counts
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
