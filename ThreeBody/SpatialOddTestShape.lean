module

public import ThreeBody.SpatialOddTestParity

/-! # Three ways to break time reversal near a perpendicular collision -/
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


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


def shape (a b c : ℝ) : Data :=
  ⟨1,11/9*((1-c^2)/4),b,a,1/4,1,0,11/9,1,c,(1-c^2)/4⟩

def Safe (a b c : ℝ) :=
  |a|≤1/4 ∧ |b|≤1/4 ∧ |c|≤1/4 ∧ ¬(a=0 ∧ b=0 ∧ c=0)

lemma sq (ha : |a|≤1/4) : a^2≤1/16 := by
  have := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at this
  linarith

lemma cross (ha : |a|≤1/4) (hb : |b|≤1/4) :
    (1/4-a*b)^2<(1-b^2)*(1-a^2) := by
  have hab : |a*b|≤(1/4)*(1/4) := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have hh : |1/4-a*b|≤1/2 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hab).1,
    (abs_le.mp hab).2]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  have ht : (3/4)*(3/4)≤(1-b^2)*(1-a^2) :=
    mul_le_mul (by linarith [sq hb]) (by linarith [sq ha]) (by norm_num) (by linarith [sq hb])
  linarith

lemma Safe.valid (h : Safe a b c) : Possible (shape a b c) := by
  obtain ⟨ha,hb,hc,_⟩ := h
  refine ⟨by norm_num [shape],?_,by norm_num [shape],by norm_num [shape],
    ?_,?_,?_,?_,(cross ha hb).le⟩
  · change 0 < 11/9*((1-c^2)/4)
    linarith [sq hc]
  · simp only [shape];ring
  · simp only [shape];ring
  · exact (sq hb).trans (by norm_num)
  exact (sq ha).trans (by norm_num [shape])

def Broken (J : ℕ → ℝ) := ¬(J 3=0 ∧ J 13=0 ∧ J 15=0)

lemma Safe.broken (h : Safe a b c) : Broken (record (shape a b c)) := by
  rintro ⟨hp,hz,hw⟩
  rw [h.valid.low (by decide)] at hp hz hw
  change 2*1*a=0 at hp
  have ha : a=0 := by linarith
  subst a
  have hl := h.valid.cusp.ne'
  change (shape 0 b c).c13=0 at hz
  rw [Data.c13,mul_assoc,mul_assoc,div_eq_zero_iff] at hz
  have hb : b=0 := by
    simp only [shape] at hz hl
    simp [hl] at hz
    exact hz
  subst b
  change (shape 0 0 c).c15=0 at hw
  rw [Data.c15] at hw
  have hc : c=0 := by
    simp only [shape] at hw hl
    simp [hl] at hw
    exact hw
  exact h.2.2.2 ⟨rfl,rfl,hc⟩

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
