module

public import ThreeBody.SpatialTurningOrbits

/-! # A continuum of physical data with the same first fifteen orders -/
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

namespace Continuum

variable {Y : Trial t} {H₀ p₀ b c u₀ L₀ : ℝ}

def setY (i : Data) (b : ℝ) : Data := {i with y := b}

/-- A family that keeps the masses and signed energy parameter fixed.
The pair is perpendicular to the line of the third body and its two
masses are equal. The spectator has positive transverse speed. -/
structure Family (i : Data) (M : Masses) (R ℓ : ℝ) : Prop where
  possible : Possible i
  scale : ScaleFor i M R ℓ
  perpendicular : i.z=0
  equal : i.w=0
  active : i.p^2 < i.V

namespace Family
variable (h : Family i M R ℓ)
include h

lemma positive : 0 < lateral i := Real.sqrt_pos.mpr (sub_pos.mpr h.active)

lemma adjusted (hb : b∈Ioo 0 (lateral i)) : Possible (setY i b) := by
  have hh := h.possible
  refine ⟨hh.size,hh.cusp,hh.single,hh.apart,hh.balance,hh.gravity,
    hh.cosine,hh.speed,?_⟩
  simp only [setY,h.perpendicular,zero_pow (by decide : 2≠0),mul_zero,sub_zero,one_mul]
  rw [←hh.speed_sq]
  exact (sq_le_sq₀ hb.1.le h.positive.le).mpr hb.2.le

lemma fixed (b : ℝ) : ScaleFor (setY i b) M R ℓ := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ := h.scale
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩

lemma low (b : ℝ) (hn : n≤15) : (setY i b).coefficient n=i.coefficient n := by
  interval_cases n <;> try rfl
  all_goals norm_num [Data.coefficient,Data.c13,Data.c15,setY,h.perpendicular,h.equal]

/-- An exact quadratic dependence of the first varying coefficient. -/
lemma high (b c : ℝ) :
    (setY i b).coefficient 16-(setY i c).coefficient 16=
      657/5200*i.Λ*i.h*(b^2-c^2) := by
  change (setY i b).c16-(setY i c).c16=_
  simp only [setY,Data.c16,h.perpendicular]
  ring

lemma separated (hb : b∈Ioo 0 (lateral i)) (hc : c∈Ioo 0 (lateral i))
    (he : (setY i b).coefficient 16=(setY i c).coefficient 16) : b=c := by
  have h₁ := h.high b c
  rw [he,sub_self] at h₁
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<657/5200)
    h.possible.cusp) h.possible.single
  exact (sq_eq_sq₀ hb.1.le hc.1.le).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left hp.ne'))

end Family

end Continuum
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
