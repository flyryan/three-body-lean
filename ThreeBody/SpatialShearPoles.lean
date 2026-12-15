module

public import ThreeBody.SpatialShearLimits
public import ThreeBody.SpatialShearFate

/-! # Exactly two exceptional velocities on each sphere -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


open LongRange (shocks)

lemma axes (hp : 1 ≤ p) (hs : Surface p x) : moment base x = 0 ↔
    x = 0 ∨ x = width p • base := by
  constructor
  · intro hh
    have hx := LongRange.collinear base_norm hh
    have he := (surface_eq hp x).mp hs
    have hm := moment_norm base x
    rw [hh,norm_zero,base_norm,he,real_inner_comm x base] at hm
    have hq : ⟪x,base⟫*(⟪x,base⟫-width p) = 0 := by linarith only [hm]
    rcases mul_eq_zero.mp hq with hz|hz
    · left
      exact hx.trans (by rw [hz,zero_smul])
    exact Or.inr (hx.trans (by rw [sub_eq_zero.mp hz]))
  rintro (rfl|rfl)
  · simp [moment]
  rw [area_right,moment_self,smul_zero]

def pole (p : ℝ) := placed p (width p • base)

lemma distinct (hp : 1 ≤ p) : coast p ≠ pole p := by
  intro he
  have hh := congrArg pair he
  rw [pole,placed_pair,coast_pair] at hh
  exact smul_ne_zero (width_pos hp).ne' (norm_ne_zero_iff.mp (by rw [base_norm];norm_num))
    hh.symm

lemma registered (hp : 1 ≤ p) : Level p (coast p) ∧ Level p (pole p) := by
  have hc : placed p 0 = coast p := by rw [placed,smul_zero,Retune.shift_zero]
  constructor
  · rw [level_iff hp,coast_pair,hc,surface_eq hp]
    simp
  rw [level_iff hp,pole,placed_pair,surface_eq hp,norm_smul,real_inner_smul_right,
    real_inner_self_eq_norm_sq,base_norm,Real.norm_eq_abs,mul_one,sq_abs]
  exact ⟨by ring,rfl⟩

lemma zero_iff (hp : 1 ≤ p) (h : Level p V) :
    ‖spin lineUp V‖ = 0 ↔ V = coast p ∨ V = pole p := by
  rw [norm_eq_zero,spin,vector_pair,axes hp ((level_iff hp).mp h).1]
  constructor
  · rintro (hz|hz)
    · left
      exact (recover h).trans (by rw [hz,placed,smul_zero,Retune.shift_zero])
    exact Or.inr ((recover h).trans (by rw [hz];rfl))
  rintro (rfl|rfl)
  · exact Or.inl (coast_pair _)
  exact Or.inr (placed_pair _ _)

/-- The two points are the only velocities at this level with even
one future contact. At both points the contacts recur forever. -/
theorem classify (hp : 1 ≤ p) (hq : p ≤ 2) (h : Level p V)
    (H : MaximalFlight mass lineUp V D f) :
    Fate ‖spin lineUp V‖ D f ∧
    ((shocks f).Infinite ↔ V = coast p ∨ V = pole p) ∧
    ((shocks f).Nonempty ↔ V = coast p ∨ V = pole p) := by
  have ht := fate H (profile hp hq h)
  have he := ht.hits.trans (zero_iff hp h)
  refine ⟨ht,he,?_,fun hr => (he.mpr hr).nonempty⟩
  rintro ⟨t,ht'⟩
  exact (zero_iff hp h).mp (by
    by_contra hn
    exact ht'.2 (ht.free hn t ht'.1).1)

end Example

end Tidal.Shear

end ThreeBody.Space
