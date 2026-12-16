module

public import ThreeBody.SpaceFlyoutCoulombOrbitMass

/-! # Any other complete explanation must itself be expanding -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

open Ejection.Cycle (masses)
open Inertia (Reading Fate Mode Report Listed Named Shows Facts Pace Distances)
local notation "rot" => Ejection.Cycle.next
variable {m : Mode} {Q' V' : Triple3} {U' : E}

open BinaryEnd (Prediction RadiusLaw Decode)
open Inertia (BoundMark DriftMark marker UnboundedTrace)
variable {δ' θ' : ℝ}
lemma Sample.flip (j : Sample h p q) : Sample h q p := by
  refine ⟨j.agree.flip,?_⟩
  have he := j.secular
  unfold Inertia.Logarithmic at *
  simpa only [zero_mul,sub_zero,←neg_div,neg_sub,neg_zero] using he.neg

lemma Outer.growth (j : Outer p a) (ha : 0 < a) : Tendsto p atTop atTop := by
  rcases j with ⟨b,hb,c,_,hv,_⟩|hv
  · have h : Tendsto (fun t => p t/t^2) atTop (𝓝 b) := hv.leading
    apply (h.pos_mul_atTop hb (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [div_mul_cancel₀ _ (sq_pos_of_pos ht).ne']
  have h : Tendsto (fun t => p t^3/t^4) atTop (𝓝 ((9/2)^2*a)) := by
    simpa only [Inertia.Fractional,zero_mul,sub_zero] using hv
  have hh : Tendsto (fun t => p t^3) atTop atTop := by
    apply (h.pos_mul_atTop (by positivity) (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [div_mul_cancel₀ _ (pow_pos ht _).ne']
  apply tendsto_atTop.2
  intro b
  filter_upwards [hh.eventually (eventually_ge_atTop (b^3))] with t ht
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp ht

lemma Result.growth (j : Result h p M e W X) (hg : Sample h p q) : Tendsto q atTop atTop := by
  obtain ⟨_,_,hj⟩ := j
  exact (hj.outer.transfer hg.flip).growth (Inertia.marker_pos M)

lemma Listed_constants (he : Listed M N) : N.G=M.G ∧ N.total=M.total := by
  rcases he with rfl|rfl|rfl
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,Ejection.Cycle.total _⟩
  exact ⟨rfl,by rw [Ejection.Cycle.total,Ejection.Cycle.total]⟩

lemma SamePair.inner (he : SamePair M N) : innerMass M = innerMass N := by
  unfold innerMass
  rcases he.2 with ⟨h,g⟩|⟨h,g⟩
  · rw [h,g]
  rw [h,g,mul_comm,add_comm]

lemma Result.fixes (hh : 0 < h) (hn : ¬ Level h p) (hd : Dominant M)
    (hg : M.G=N.G) (hm : M.total=N.total)
    (j : Result h p M e W X) (o : Result h p N e' W' Y) :
    SamePair M N ∧ e=e' ∧ ‖W‖=‖W'‖ ∧ ∀ t, ‖X t‖=‖Y t‖ := by
  obtain ⟨he,hv,hk,hb,hx⟩ := j.same hh hn o
  have hc : Comparable M N := ⟨hg,hm,hb,hk⟩
  have hs := hc.dominant hd
  refine ⟨hs,he,?_,fun t => ?_⟩
  · rw [leading,leading,hc.outside,mul_right_inj' (outer_pos N).ne'] at hv
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hv
  · have hy := congrFun hx t
    rw [wave,wave,hs.inner] at hy
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (inner_pos N)).ne' hy

end Echo

end Tidal.LongRange

end ThreeBody.Space
