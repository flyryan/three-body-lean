module

public import ThreeBody.SpaceFlyoutCoulombMassKey

/-! # Scalar tests using known masses and the inertia trace, with no energy input -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)

theorem Fractional.leading (h : Fractional p a c) : Quadratic p a := by
  unfold Fractional at h
  have hs : Tendsto (fun t => (p t/t^2-a)^3) atTop (𝓝 0) := by
    apply (h.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hs (ε^3) (by positivity)] with t ht
  rw [Real.dist_eq,sub_zero,abs_pow] at ht
  rw [Real.dist_eq]
  exact lt_of_not_ge fun h' => ht.not_ge (pow_le_pow_left₀ hε.le h' 3)

lemma Quadratic.unique (h : Quadratic p a) (k : Quadratic p b) : a = b :=
  tendsto_nhds_unique h k

lemma Fractional.unique (h : Fractional p a b) (k : Fractional p c ℓ) :
    a = c ∧ b = ℓ := by
  obtain rfl := h.leading.unique k.leading
  exact ⟨rfl,tendsto_nhds_unique h k⟩

lemma Logarithmic.unique (h : Logarithmic p a b) (k : Logarithmic p c ℓ) :
    a = c ∧ b = ℓ := by
  obtain rfl := h.leading.unique k.leading
  exact ⟨rfl,tendsto_nhds_unique h k⟩

/-- The two-cluster marker, with A the leading coefficient and B the
coefficient of 2 t log t. -/
def BoundMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, ∃ b > 0, Logarithmic p a b ∧ a*b^2 = marker M

/-- One escape at positive speed and one parabolic pair. -/
def MixedMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, Fractional p a (signature M)

/-- Three distinct velocity limits. -/
def FastMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, ∃ b > 0, Logarithmic p a b ∧ kappa M ^ 2 ≤ a*b^2

/-- Three mutually parabolic separations. -/
def SlowMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ c ≥ (9/2*kappa M)^2, Fractional p 0 c

/-- One parabolic escape from a bounded pair. -/
def DriftMark (M : Masses) (p : ℝ → ℝ) :=
  Fractional p 0 ((9/2)^2 * marker M)

lemma BoundMark.eq {N : Masses} (h : BoundMark M p) (k : BoundMark N p) :
    marker M = marker N := by
  obtain ⟨a,_,b,_,h,hm⟩ := h
  obtain ⟨c,_,d,_,k,hn⟩ := k
  obtain ⟨rfl,rfl⟩ := h.unique k
  exact hm.symm.trans hn

lemma MixedMark.eq {N : Masses} (h : MixedMark M p) (k : MixedMark N p) :
    signature M = signature N := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact (h.unique k).2

lemma DriftMark.eq {N : Masses} (h : DriftMark M p) (k : DriftMark N p) :
    marker M = marker N :=
  mul_left_cancel₀ (by norm_num : (9/2:ℝ)^2 ≠ 0)
    (Fractional.unique h k).2

end Inertia

end Tidal.LongRange

end ThreeBody.Space
