module

public import ThreeBody.SpatialPrefixUnique

/-! # An explicit two-sign test for the exceptional case without solving polynomial systems -/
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

/-- When testing for infinitely many possibilities we can set the
remaining projection to zero. The tenth coefficient gives the third
body's strength and the fourteenth the scaled mass product. -/
def perpendicular (J : Coeff) (a : ℝ) : Data :=
  let h := -Sweep.moment J a
  let r := 2002/(81*h)*(J 14/J 4+1213*a^5/252252-2*a^2*h/637)
  let g := J 4*h/(J 0*r)
  ⟨J 0,J 4,0,Sweep.radial J,0,Counts.offset J a+g,a,g,h,0,r⟩

lemma recover_mix (hi : MatchAt J 15 i) (hf : Free 15 i) :
    2002/(81*i.h)*(J 14/J 4+1213*i.a^5/252252-2*i.a^2*i.h/637)=i.r := by
  have hw := hf.2.2.resolve_left (by decide)
  have hu := hi.possible.single
  have hv := hi.possible.cusp
  rw [hi.eight.quartic,hi.eight.cusp,Data.c14,second,third,fourth,hf.1,hw]
  field_simp
  ring

lemma recover_zero (hi : MatchAt J 15 i) (hf : Free 15 i) :
    perpendicular J i.a=Continuum.setY i 0 := by
  have hh : -Sweep.moment J i.a=i.h := by rw [hi.eight.moment,second,hf.1];ring
  have hg : J 4*i.h/(J 0*i.r)=i.g := by
    rw [hi.eight.cusp,hi.eight.size,div_eq_iff
      (mul_pos hi.possible.size hi.possible.mix).ne']
    linear_combination -hi.possible.balance
  have hw := hf.2.2.resolve_left (by decide)
  unfold perpendicular
  simp only [hh,recover_mix hi hf,hg,hi.eight.radial,hi.eight.offset,sub_add_cancel]
  simp only [hi.eight.size,hi.eight.cusp,Continuum.setY,hf.1,hw]

def passes (J : Coeff) (a : ℝ) : Prop :=
  let i := perpendicular J a
  MatchAt J 15 i ∧ i.p^2 < i.V

def root (J : Coeff) := √(28*J 8/J 4)

/-- A finite test on the supplied numbers. One square root and the two
signs suffice. Invalid data cannot pass. -/
theorem test (J : Coeff) :
    Allows J 15 ↔ passes J (root J) ∨ passes J (-root J) := by
  constructor
  · rintro ⟨i,hi,hf⟩
    have h : passes J i.a := by
      unfold passes
      rw [recover_zero hi hf]
      exact ⟨vary hi hf (by simpa only [zero_pow (by decide : 2≠0)] using (sub_nonneg.mpr hi.possible.speed)),hf.2.1⟩
    have he : root J=|i.a| := by rw [root,hi.eight.shift,Real.sqrt_sq_eq_abs]
    rcases le_total 0 i.a with h₁|h₁
    · left
      rwa [he,abs_of_nonneg h₁]
    right
    rwa [he,abs_of_nonpos h₁,neg_neg]
  have ok (a : ℝ) (h : passes J a) : Allows J 15 :=
    ⟨_,h.1,rfl,h.2,Or.inr rfl⟩
  exact Or.rec (ok _) (ok _)

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
