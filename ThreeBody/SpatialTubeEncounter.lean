module

public import ThreeBody.SpatialTubeDimension
public import ThreeBody.SpaceFlyoutPeriMap

/-! # An actual visit to a specified distance at a finite physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
open BoundedPair (lengthAt)
open Tilt (mass)
open Depth (Pass)
variable (H : Curve φ) {R : ℝ}

/-- A strict physical event: at a finite nonnegative time the inner
distance is smaller than R, with the initial data in the allowed range. -/
def close (φ : ℝ → ℝ) (R : ℝ) : Set ℝ :=
  {k | |k| ≤ 1/100 ∧ ∃ D f, MaximalFlight mass Tilt.initial (Tilt.velocity (φ k) k) D f ∧
    ∃ t ≥ 0, t ∈ D ∧ lengthAt f t < R}

lemma close_finite (φ : ℝ → ℝ) (R : ℝ) : volume (close φ R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_Icc_lt_top (a:=-(1/100:ℝ)) (b:=1/100)).ne
    (measure_mono ?_)
  exact fun _ hk => abs_le.mp hk.1

lemma from_min (F : Sweep (φ k) k) (h : closest F < R) : k ∈ close φ R := by
  refine ⟨F.trial.small,F.D,F.f,F.trial.run,?_⟩
  by_contra! hh
  apply h.not_ge
  refine le_csInf ⟨_,0,le_rfl,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact hh t ht (F.duration ht).1

include H

lemma to_min (hk : k ∈ close φ R) : ∃ F : Sweep (φ k) k, closest F < R := by
  obtain ⟨hs,D,f,run,t,ht,_,hl⟩ := hk
  have F : Trial (φ k) k D f := ⟨run,H.fast k,hs⟩
  obtain ⟨α,hα⟩ := F.exists_ray
  let G : Sweep (φ k) k := ⟨D,f,α,F,hα⟩
  exact ⟨G,lt_of_le_of_lt (closes G ht) hl⟩

theorem open_pass (hR : R ≤ 1) :
    k ∈ close φ R ↔ |k| ≤ 1/100 ∧ ∃ n, (Pass.atIndex n).map φ k ^ 2/4 < R := by
  constructor
  · intro hk
    refine ⟨hk.1,?_⟩
    obtain ⟨hs,D,f,run,t,ht,_,hl⟩ := hk
    have F : Trial (φ k) k D f := ⟨run,H.fast k,hs⟩
    obtain ⟨α,hα⟩ := F.exists_ray
    let G : Sweep (φ k) k := ⟨D,f,α,F,hα⟩
    by_contra! hh
    refine hl.not_ge (G.minimize hR ?_ ht)
    intro n
    change R ≤ (Pass.atIndex n).distance G
    rw [(Pass.atIndex n).distance_eq]
    exact hh n
  rintro ⟨hk,n,hn⟩
  obtain ⟨F⟩ := H.pull hk
  have ht := (F.date_pos n).le
  refine ⟨hk,F.D,F.f,F.trial.run,F.date n,ht,(F.duration ht).1,?_⟩
  change (Pass.atIndex n).distance F < R
  rw [(Pass.atIndex n).distance_eq]
  exact hn

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
