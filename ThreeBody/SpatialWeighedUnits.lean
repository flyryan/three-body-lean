module

public import ThreeBody.SpatialWeighedPlans

/-! # The size fixes the physical units once a pair is chosen -/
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

structure Pair (r₀ : Prior) (i j : Data) : Prop where
  aValid : Possible i
  bValid : Possible j
  left : r₀.holds (energy i) (spin i)
  right : r₀.holds (energy j) (spin j)
  units : ∃ M R ℓ R' ℓ', ScaleFor i M R ℓ ∧ ScaleFor j M R' ℓ'
  rows : r₀.reads i.coefficient j.coefficient

structure EqualScale (i j : Data) : Prop where
  size : i.I=j.I
  cusp : i.Λ=j.Λ
  radial : i.p=j.p
  gravity : i.g=j.g
  pull : i.h=j.h
  skew : i.w=j.w
  mix : i.r=j.r

namespace Pair
variable (h : Pair r₀ i j)
include h

lemma common : EqualScale i j := by
  obtain ⟨M,R,l,S,m,hi,hj⟩ := h.units
  have hz : i.I=j.I := h.rows 0 r₀.basic.1
  have he : i.c3=j.c3 := h.rows 3 r₀.basic.2.1
  have hh : R^2=S^2 := mul_left_cancel₀ (outer_pos M).ne'
    (hi.weight.trans (hz.trans hj.weight.symm))
  have hr := (sq_eq_sq₀ hi.far.le hj.far.le).mp hh
  have hl : l=m := (show Odd (3:ℕ) by decide).pow_injective (hi.cube.trans hj.cube.symm)
  subst S m
  rw [Data.c3,Data.c3,hz] at he
  exact ⟨hz,hi.cusp.symm.trans hj.cusp,
    mul_left_cancel₀ (mul_pos (by norm_num) h.bValid.size).ne' he,hi.full.symm.trans hj.full,
    hi.single.symm.trans hj.single,hi.shift.symm.trans hj.shift,hi.mix.symm.trans hj.mix⟩

lemma sixth (hm : r₀.energy=none ∨ r₀.spin=none) :
    j.I*(i.V-j.V)+j.Λ*(i.a-j.a)=0 := by
  have hh : i.c6=j.c6 := h.rows 6 (r₀.basic.2.2.2.1 hm)
  rw [Data.c6,Data.c6,h.common.size,h.common.cusp,h.common.gravity] at hh
  linear_combination hh

lemma supplied_energy (he : r₀.energy≠none) :
    9*j.I*(i.V-j.V)+10*j.Λ*(i.a-j.a)=0 := by
  have hh := r₀.same_energy h.left h.right he
  rw [energy,energy,h.common.size,h.common.cusp,h.common.gravity] at hh
  linear_combination 18*hh

lemma supplied_spin (hs : r₀.spin≠none) : i.V=j.V := by
  have hh := r₀.same_spin h.left h.right hs
  rw [spin,spin,h.common.size,h.common.radial] at hh
  linarith only [mul_left_cancel₀ (pow_ne_zero 2 h.bValid.size.ne') hh]

end Pair

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
