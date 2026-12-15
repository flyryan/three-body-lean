module

public import ThreeBody.SpaceFlyoutMomentsAxis

/-! # Uniform shape control without a noncollision hypothesis -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
variable (g : Trial p k D f) (hk : |k| ≤ 1/100000)
include g hk

lemma little_spin (ht : 0 ≤ t) : |signed f t| ≤ 3/200000 := by
  have h := (Shift.Cost.launch g ht).trans (show 1/(200000*p) ≤ 1/200000 by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [g.fast])
  linarith only [abs_sub_abs_le_abs_sub (signed f t) k,hk,h]

lemma vector_close (ht : 0 ≤ t) : ‖lenz mass f t + base‖ ≤ 1/80000 := by
  have h₀ : lenz mass f 0 = (k^2/2-1) • base := congrArg Point.a g.initial_value
  have h₁ : ‖lenz mass f 0 + base‖ ≤ 1/100000000 := by
    rw [h₀,show (k^2/2-1) • base + base = (k^2/2) • base by module,
      norm_smul_of_nonneg (by positivity),base_norm]
    linarith only [sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2]
  have h₂ := Shift.Cost.over g (m:=lenz mass f) (by norm_num : (0:ℝ)<6)
    (fun u hu => ⟨_,g.vector_rate hu,g.radial_shift hu⟩) le_rfl ht
  have h₃ : 6/(99/50*p*clearance mass 2 f 0^2) ≤ 1/81000 := by
    rw [clearance,initial_radius g.run,div_le_iff₀ (by have := g.fast;norm_num;positivity)]
    linarith only [g.fast]
  rw [show lenz mass f t+base =
    lenz mass f t-lenz mass f 0+(lenz mass f 0+base) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (h₂.trans h₃) h₁).trans (by norm_num))

lemma close_base (ht : 0 ≤ t) :
    ‖pair (f t) - lengthAt f t • base‖ ≤ 23/1000000 := by
  have he := g.leg.vector_dist (t:=t) ht
  rw [g.norm_spin ht,central] at he
  have hb := mul_le_mul (g.unit_motion ht) (little_spin g hk ht) (abs_nonneg _) (by norm_num)
  have hr : lengthAt f t ≤ 11/10 := g.short ht
  have hn : 0 ≤ lengthAt f t := norm_nonneg _
  rw [show pair (f t) - lengthAt f t • base =
    pair (f t) + lengthAt f t • lenz mass f t -
      lengthAt f t • (lenz mass f t + base) by module]
  apply (norm_sub_le _ _).trans
  rw [he,norm_smul_of_nonneg hn]
  have hx := mul_le_mul hr (vector_close g hk ht) (norm_nonneg _) (by norm_num)
  change lengthAt f t * _ * _ ≤ _ at hb
  linarith only [hb,hx]

end Tidal.Shooting.Moments

end ThreeBody.Space
