module

public import ThreeBody.SpaceFlyoutPreciseEdges

/-! # All and only the collision launches in the strip -/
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
open _root_.ThreeBody.Space.Tidal.Shooting.Steps
namespace Signal
variable (H : Signal p)
include H

theorem exact_set :
    collisionSet (fun _ => p) launchLow launchHigh =
      (Curve.constant H.one).contact '' Icc 19629 19650 := by
  let g := Curve.constant H.one
  ext k
  constructor
  · rintro ⟨hk,D,f,h,t,_,ht,hz⟩
    obtain ⟨τ,hτ⟩ := applies g (zone_allowed hk) h
    obtain ⟨i,_,hi⟩ := (pass_zero hτ ht).mp hz
    exact ⟨i,(H.indices i).mp (hi ▸ (show k ∈ zone from hk)), hi.symm⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨D,f,τ,h⟩ := realize g (g.index i).1
  have hh := unique_zero (n:=i) h
  exact ⟨(H.indices i).mpr hi,D,f,h.launch,τ i,hh.2.1,hh.1.le,hh.2.2.1⟩

theorem count :
    (collisionSet (fun _ => p) launchLow launchHigh).ncard = 22 := by
  rw [H.exact_set,Set.ncard_image_of_injective _ (Curve.constant H.one).ordered.injective,
    ←Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc]

theorem levels (hs : Strip (Curve.constant H.one) launchLow launchHigh) :
    Levels (Curve.constant H.one) launchLow launchHigh 19629 19650 :=
  ⟨hs,by norm_num [launchLow,launchHigh],Or.inr (by decide),H.indices⟩

theorem date (hn : n ∈ Icc 19629 19650)
    (hf : MaximalFlight mass initial
      (Tilt.velocity p ((Curve.constant H.one).contact n)) D f) :
    ∃ t ∈ D, 0 < t ∧
      t ∈ Icc (1570796296/10^9*((n:ℝ)+1/2)) (1570796358/10^9*((n:ℝ)+1/2)) ∧
      (∀ u ≥ 0, lengthAt f u = 0 ↔ u = t) ∧
      (∀ u ≥ 0, ¬ Sundman.ordinary (f u) ↔ u = t) := by
  let g := Curve.constant H.one
  obtain ⟨S,rfl,rfl⟩ := from_launch g (g.index n).1 hf
  obtain ⟨ht,hd,_,h₁,h₂⟩ := unique_zero (n:=n) (report g S)
  exact ⟨S.date n,hd,ht,precise_calendar S (zone_small ((H.indices n).mpr hn)) n,h₁,h₂⟩

end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
