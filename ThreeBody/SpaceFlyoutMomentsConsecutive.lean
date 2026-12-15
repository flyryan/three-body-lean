module

public import ThreeBody.SpaceFlyoutMomentsPhysical

/-! # A consecutive block of exactly twenty-one or twenty-two actual collisions -/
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
open Tidal.Shooting.Steps
variable {g : Curve φ}
variable {j u : ℕ}

/-- Consecutive pass indices, in decreasing order of the launch velocity. -/
structure Levels (g : Curve φ) (a b : ℝ) (m n : ℕ) : Prop where
  strip : Strip g a b
  width : b-a = 1/10^12
  count : m+20 = n ∨ m+21 = n
  exact : ∀ i, g.contact i ∈ Icc a b ↔ i ∈ Icc m n

namespace Strip
variable (H : Strip g a b)
include H

theorem consecutive (hd : b-a = 1/10^12) :
    ∃ m n, Levels g a b m n := by
  have hab : a ≤ b := by linarith only [hd]
  obtain ⟨i,h₁⟩ := (H b ⟨hab,le_rfl⟩).near.crossing
  obtain ⟨j,h₂⟩ := (H a ⟨le_rfl,hab⟩).near.crossing
  have he := H.many hd h₁ h₂
  have hr (l : ℕ) : a ≤ g.contact l ↔ l ≤ j := by
    constructor
    · intro hl
      by_contra! hm
      exact h₂.after.not_ge (hl.trans (g.ordered.antitone hm))
    exact fun hl => h₂.before.trans (g.ordered.antitone hl)
  rcases h₁.before.eq_or_lt with hh|hh
  · have hu := H.few hd h₁ h₂ le_rfl (by omega) hh.ge
    refine ⟨i,j,H,hd,by omega,fun l => ?_⟩
    rw [mem_Icc,mem_Icc,hr,hh,g.ordered.le_iff_ge]
    exact and_comm
  have hu := H.few hd h₁ h₂ (Nat.le_succ i) (by omega) h₁.after.le
  refine ⟨i+1,j,H,hd,by omega,fun l => ?_⟩
  rw [mem_Icc,mem_Icc,hr]
  constructor
  · rintro ⟨hl,hk⟩
    exact ⟨g.ordered.lt_iff_gt.mp (hk.trans_lt hh),hl⟩
  exact fun h => ⟨h.2,(g.ordered.antitone h.1).trans h₁.after.le⟩

end Strip

namespace Levels
variable (H : Levels g a b m n)
include H

lemma nonempty : m ≤ n := by have := H.count; omega

lemma measured (hi : i ∈ Icc m n) : Band g (g.contact i) :=
  H.strip _ ((H.exact i).mpr hi)

theorem first_last : 19563 ≤ m ∧ n ≤ 19720 :=
  ⟨(H.measured (i:=m) ⟨le_rfl,H.nonempty⟩).index.1,
    (H.measured (i:=n) ⟨H.nonempty,le_rfl⟩).index.2⟩

theorem physical :
    collisionSet φ a b = g.contact '' Icc m n := by
  rw [H.strip.physical]
  ext k
  constructor
  · rintro ⟨hk,i,rfl⟩
    exact ⟨i,(H.exact i).mp hk,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨(H.exact i).mpr hi,i,rfl⟩

theorem adjacent (hi : i ∈ Icc m n) :
    4571/10^17 ≤ g.contact i-g.contact (i+1) ∧
    g.contact i-g.contact (i+1) ≤ 4758/10^17 :=
  (H.measured hi).interval.spacing (H.measured hi)

theorem cardinal : (collisionSet φ a b).ncard = 21 ∨ (collisionSet φ a b).ncard = 22 := by
  rw [H.physical,Set.ncard_image_of_injective _ g.ordered.injective,
    ←Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc]
  have hh := H.count
  omega

end Levels

end Tidal.Shooting.Moments

end ThreeBody.Space
