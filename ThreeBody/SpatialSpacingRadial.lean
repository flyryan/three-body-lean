module

public import ThreeBody.SpatialSmoothResults

/-! # Recovering the radial velocity variable even at a binary contact -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

open Burrau (pair)
open RadialPhase (lenz pairing vector)
open Newton.Ribbon.Sec (Bound)
variable {F : Sweep p k} {G : Sweep q l}

lemma pairing_identity (F : Sweep p k) (s : ℝ) :
    ⟪(F.point s).a,(F.point s).w⟫ = -F.radial s := by
  let x := pair (F.f (F.α s))
  let v := pair (deriv F.f (F.α s))
  change ⟪lenz mass F.f (F.α s), ‖x‖ • v⟫ = -⟪x,v⟫
  by_cases h : x=0
  · simp [h]
  rw [lenz,ite_eq_right h,two]
  change ⟪vector 2 x v, ‖x‖ • v⟫ = -⟪x,v⟫
  rw [vector,real_inner_smul_right,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hx := norm_pos_iff.mpr h
  field_simp
  ring

lemma vector_small (F : Sweep p k) (hs : 0 ≤ s) : ‖(F.point s).a‖ ≤ 2 := by
  have ha : ‖(F.point s).a+base‖ ≤ 1/1000 := F.trial.eccentric (F.ray.nonneg hs)
  have hh := norm_sub_le ((F.point s).a+base) base
  rw [add_sub_cancel_right,Tilt.base_norm] at hh
  linarith only [ha,hh]

lemma radial_change (K : Sweep.Matched F G b δ) (hs : 0 ≤ s) :
    |F.radial s-G.radial s| ≤ 4*scale (runway b s) δ := by
  have h := K.near hs
  have h₀ : Bound (scale (runway b s) δ) 2 (9/20) (F.point s).a (G.point s).a :=
    ⟨vector_small _ hs,vector_small _ hs,h.eccentricity⟩
  have hi := (h₀.innerProd h.impulse).rise
  rw [Real.norm_eq_abs,pairing_identity,pairing_identity,neg_sub_neg,abs_sub_comm] at hi
  linarith only [hi,h.amplitude]

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
