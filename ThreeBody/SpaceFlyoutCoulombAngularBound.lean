module

public import ThreeBody.SpaceFlyoutCoulombFixedSpin

/-! # Far from a tight binary the external angular momentum remains bounded -/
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

open Ejection (Short radialSpeed radialAccel distance)
open Ejection.Cycle (masses)
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Forward (split_size)
open BoundedPair (binding binding_pos)
namespace Drifting

variable {d₀ ℓ₀ : ℝ}
open Shooting.Inclined (total angular_vector vector_eq)

namespace Remote
variable (j : Remote M e D f)

def reserve (M : Masses) (e : ℝ) :=
  √(2*innerMass M*Ejection.weight M * Ejection.scale M e)

lemma small_spin (h : Physical M e f t) (he : e < 0) (ho : Sundman.ordinary (f t))
    (hb : lengthAt f t ≤ Ejection.scale M e) (hs : lengthAt f t ≤ separation (f t)) :
    ‖innerMass M • spin (f t) (deriv f t)‖ ≤ reserve M e := by
  have hi := inner_pos M
  have hw := Ejection.weight_pos M
  have hr : 0 < lengthAt f t := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hz := Forward.binding_bound M hr le_rfl hs
  have hv := (h.regular ho).1
  rw [Masses.energyOf] at hv
  have hp := Forward.contribution M (deriv f t)
  have hc : innerMass M * ‖pair (deriv f t)‖^2 ≤ 2*(Ejection.weight M/lengthAt f t) := by
    linarith only [hp,hv,he,hz]
  field_simp at hc
  apply Real.le_sqrt_of_sq_le
  rw [norm_smul,Real.norm_of_nonneg hi.le,mul_pow,spin,moment_norm]
  change innerMass M^2 * (lengthAt f t^2 * _ - _) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hc (mul_pos hi hr).le,
    mul_le_mul_of_nonneg_left hb (mul_pos hi hw).le,
    mul_nonneg (sq_nonneg (innerMass M)) (sq_nonneg ⟪pair (f t),pair (deriv f t)⟫)]

include j

lemma near : ∀ᶠ t in atTop, 0 ≤ t ∧
    lengthAt f t ≤ Ejection.scale M e ∧
    0 < distance M (Ejection.scale M e) f t ∧
    lengthAt f t ≤ separation (f t) := by
  filter_upwards [j.inner,eventually_ge_atTop (0:ℝ),
    j.outside.eventually (eventually_gt_atTop (2*Ejection.scale M e))] with t h₁ ht h₂
  have hd : 0 < distance M (Ejection.scale M e) f t := by
    rw [distance,Ejection.gap_eq M h₁]
    exact sub_pos.mpr h₂
  exact ⟨ht,h₁,hd,h₁.trans <| (le_add_of_nonneg_left hd.le).trans
    (Ejection.gap_sep M _ _)⟩

lemma far : ∀ᶠ t in atTop, t ∈ D ∧ 0 < separation (f t) ∧ 0 < rho M f t := by
  filter_upwards [j.near] with t ht
  exact ⟨j.full ht.1,j.short.distances ht.2.2.1⟩

lemma at_regular :
    ∃ b ≥ 0, ∀ᶠ t in atTop, Sundman.ordinary (f t) → ‖outerSpin M f t‖ ≤ b := by
  obtain ⟨A,hA⟩ := fixed j.law j.full
  have hm := outer_pos M
  refine ⟨(‖A‖ + reserve M e)/outerMass M,
    div_nonneg (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hm.le,?_⟩
  filter_upwards [j.near] with t ht
  intro ho
  have hp := j.law.laws t (j.full ht.1)
  have hb := small_spin hp j.short.negative ho ht.2.1 ht.2.2.2
  have he := hA t ht.1 ho
  rw [split_spin hp ho] at he
  rw [le_div_iff₀ hm,mul_comm,←Real.norm_of_nonneg hm.le,←norm_smul,
    eq_sub_of_add_eq' he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hb)

lemma angular : ∃ b ≥ 0, ∀ᶠ t in atTop, ‖outerSpin M f t‖ ≤ b := by
  obtain ⟨b,hb,hr⟩ := j.at_regular
  obtain ⟨T,hT⟩ := eventually_atTop.1 hr
  refine ⟨b,hb,?_⟩
  filter_upwards [j.far,eventually_gt_atTop T] with t ht hl
  have hp := j.law.laws t ht.1
  have hy := (Ejection.spectator_diff hp ht.2.1).continuousAt
  have hv := (Ejection.spectator_law j.law ht.1 ht.2.1).continuousAt
  have hc : ContinuousAt (outerSpin M f) t := moment_limit hy hv
  apply le_of_tendsto (hc.norm.mono_left (nhdsWithin_le_nhds (s:={t}ᶜ)))
  filter_upwards [hp.isolated,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)] with u ho hu
  exact hT u hu.le ho

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space
