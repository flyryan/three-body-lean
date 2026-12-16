module

public import ThreeBody.SpatialSymmetryQueriesStretch
public import ThreeBody.SpatialRadialLimitPositive

/-! # A three-parameter physical neighborhood of the decoupled limit -/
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


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

/-- The pure binary input is a boundary value. Positive x gives genuine
equal-partner masses. The two free velocity and direction components
will be varied within a small diamond about the symmetric record. -/
def patch (x a b : ℝ) : Data :=
  let r := x^2/4
  let g := 2*x^3/9
  ⟨x,1+x*r,b,a,x/4,1,-1,g*(1+x*r),g*x*r,0,r⟩

lemma origin : patch 0 0 0=RadialLimit.limit := by
  norm_num [patch,RadialLimit.limit]

structure Near (x a b : ℝ) : Prop where
  pos : 0<x
  small : x≤1
  first : |a|≤x/4
  second : |b|≤x/4

variable {x₀ : ℝ}

lemma Near.valid (h : Near x₀ a b) : Possible (patch x₀ a b) := by
  have hx := h.pos
  have ha : |a|≤1/4 := h.first.trans (by linarith [h.small])
  have hb : |b|≤1/4 := h.second.trans (by linarith [h.small])
  have hm := sq ha
  have hn := sq hb
  refine ⟨hx,?_,?_,?_,?_,?_,hn.trans (by norm_num),hm.trans (by norm_num [patch]),?_⟩
  · dsimp [patch];positivity
  · dsimp [patch];positivity
  · dsimp [patch]
    linarith only [pow_pos hx 3]
  · dsimp [patch];ring
  · dsimp [patch];ring
  change (x₀/4-a*b)^2≤(1-b^2)*(1-a^2)
  have hab : |a*b|≤(1/4)*(1/4) := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have hh : |x₀/4-a*b|≤1/2 := by
    rw [abs_le]
    constructor <;> linarith [h.small,(abs_le.mp hab).1,(abs_le.mp hab).2]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  have ht : (3/4)*(3/4)≤(1-b^2)*(1-a^2) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith only [hs,ht]

lemma Near.active (h : Near x₀ a b) : (patch x₀ a b).p^2 < (patch x₀ a b).V :=
  (OddTest.sq (show |a|≤1/4 from h.first.trans (by linarith [h.small]))).trans_lt (by norm_num [patch])

lemma Near.different (h : Near x₀ a b) (hd : ¬(a=0 ∧ b=0)) :
    Broken (record (patch x₀ a b)) := by
  rintro ⟨hp,hz,_⟩
  rw [h.valid.low (by decide)] at hp hz
  have hx := h.pos
  change 2*x₀*a=0 at hp
  have ha := (mul_eq_zero.mp hp).resolve_left (by positivity)
  subst a
  change (patch x₀ 0 b).c13=0 at hz
  have h₁ := h.valid.cusp.ne'
  have h₂ := h.valid.single.ne'
  simp only [Data.c13,patch] at hz h₁ h₂
  simp [h₁,h₂,hx.ne'] at hz
  exact hd ⟨rfl,hz⟩

lemma symm (h : Near x₀ 0 0) (hn : n%2=1) : record (patch x₀ 0 0) n=0 := by
  have ht := odd h.valid hn
  rw [show opposite (patch x₀ 0 0)=patch x₀ 0 0 by simp [opposite,patch]] at ht
  linarith only [ht]

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
