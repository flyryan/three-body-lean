module

public import ThreeBody.SpatialPrefixBound

/-! # The exact interval of sixteenth coefficients when a velocity projection is free -/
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

open Continuum

/-- Keeping the first fourteen or fifteen observations fixed leaves,
in the exceptional case, the closed interval of velocity projections. -/
lemma vary (hi : MatchAt J n i) (hf : Free n i)
    {b : ℝ} (hb : b^2 ≤ i.V-i.p^2) : MatchAt J n (setY i b) := by
  have h := hi.possible
  refine ⟨hi.low,hi.high,⟨h.size,h.cusp,h.single,h.apart,h.balance,h.gravity,
    h.cosine,h.speed,?_⟩,?_⟩
  · simpa only [setY,hf.1,zero_pow (by decide : 2≠0),mul_zero,sub_zero,one_mul] using hb
  intro m hm
  apply Eq.trans _ (hi.agrees _ hm)
  have hm' := hm.trans hi.high
  interval_cases m <;> try rfl
  · simp only [Data.coefficient,Data.c13,setY,hf.1,mul_zero,zero_mul]
  have hw : i.w=0 := hf.2.2.resolve_left (by omega)
  simp only [Data.coefficient,Data.c15,setY,hw,hf.1,mul_zero,zero_mul]

def rate (i : Data) := 657/5200*i.Λ*i.h

lemma rate_pos (h : Possible i) : 0 < rate i :=
  mul_pos (mul_pos (by norm_num) h.cusp) h.single

def baseY (i : Data) := (setY i 0).c16

lemma quadratic (hz : i.z=0) (v : ℝ) :
    (setY i v).c16=baseY i+rate i*v^2 := by
  simp only [baseY,setY,Data.c16,rate,hz]
  ring

open Classical in
def ends (n : ℕ) (i : Data) :=
  if Free n i then (baseY i,baseY i+rate i*(i.V-i.p^2)) else (i.c16,i.c16)

lemma ends_free (hf : Free n i) :
    ends n i=(baseY i,baseY i+rate i*(i.V-i.p^2)) := by
  simp [ends,hf]

lemma nontrivial (hi : Possible i) (hf : Free n i) :
    (ends n i).1<(ends n i).2 := by
  rw [ends_free hf]
  exact lt_add_of_pos_right _ (mul_pos (rate_pos hi) (sub_pos.mpr hf.2.1))

lemma contains (hi : Possible i) :
    i.c16∈Icc (ends n i).1 (ends n i).2 := by
  by_cases h : Free n i
  · have hr : i.c16=baseY i+rate i*i.y^2 := quadratic h.1 i.y
    rw [ends_free h,hr]
    have hh := hi.gram
    simp only [h.1,mul_zero,sub_zero,zero_pow (by decide : 2≠0),one_mul] at hh
    exact ⟨le_add_of_nonneg_right (mul_nonneg (rate_pos hi).le (sq_nonneg _)),
      add_le_add_right (mul_le_mul_of_nonneg_left hh (rate_pos hi).le) _⟩
  simp [ends,h]

lemma free_fill {x₀ : ℝ} (hi : MatchAt J n i) (h : Free n i)
    (hx : x₀∈Icc (ends n i).1 (ends n i).2) :
    ∃ b, MatchAt J n (setY i b) ∧ (setY i b).c16=x₀ := by
  rw [ends_free h] at hx
  have hp := rate_pos hi.possible
  change baseY i ≤ x₀ ∧ x₀ ≤ baseY i+rate i*(i.V-i.p^2) at hx
  let y := (x₀-baseY i)/rate i
  have hy : 0≤y := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have ht : y ≤ i.V-i.p^2 := (div_le_iff₀ hp).mpr
    (by linarith only [hx.2])
  refine ⟨√y,vary hi h (by rwa [Real.sq_sqrt hy]),?_⟩
  rw [quadratic h.1,Real.sq_sqrt hy,show rate i*y=x₀-baseY i from
    mul_div_cancel₀ _ hp.ne',add_sub_cancel]

/-- Every intermediate value is attained, including both limiting directions. -/
lemma fill {x₀ : ℝ} (hi : MatchAt J n i) (hx : x₀∈Icc (ends n i).1 (ends n i).2) :
    ∃ j, MatchAt J n j ∧ j.c16=x₀ := by
  by_cases h : Free n i
  · obtain ⟨b,hb,he⟩ := free_fill hi h hx
    exact ⟨_,hb,he⟩
  refine ⟨i,hi,?_⟩
  simpa [ends,h,eq_comm] using hx

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
