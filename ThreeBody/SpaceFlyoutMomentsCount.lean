module

public import ThreeBody.SpaceFlyoutMomentsSpacing

/-! # Counting the isolated collision settings in a prescribed velocity interval -/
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

/-- All velocities in a closed interval have the certified outward speed
and final spin. Small intervals can cross a known number of contact levels. -/
def Strip (g : Curve φ) (a b : ℝ) := ∀ k ∈ Icc a b, Band g k

lemma Across.order (hh : Across g b i) (hl : Across g a j) (hab : a ≤ b) :
    i ≤ j := by
  by_contra! hij
  exact hl.after.not_ge (hab.trans (hh.before.trans (g.ordered.antitone hij)))

lemma Across.unique (h₁ : Across g k i) (h₂ : Across g k j) : i = j :=
  le_antisymm (h₁.order h₂ le_rfl) (h₂.order h₁ le_rfl)

lemma Band.interval (hb : Band g (g.contact i)) : Across g (g.contact i) i := by
  obtain ⟨j,hj⟩ := hb.near.crossing
  have h₁ := g.ordered.le_iff_ge.mp hj.before
  have h₂ := g.ordered.lt_iff_gt.mp hj.after
  have he : j = i := by omega
  subst j
  exact hj

namespace Strip
variable (H : Strip g a b)
include H

lemma on_step (hab : a ≤ b) (hh : Across g b i) (hl : Across g a j) (ht : n ∈ Icc i j) :
    4571/10^17 ≤ g.contact n-g.contact (n+1) ∧
    g.contact n-g.contact (n+1) ≤ 4758/10^17 := by
  rcases ht.1.eq_or_lt with hn|hn
  · subst n
    exact hh.spacing (H b ⟨hab,le_rfl⟩)
  have hm := H (g.contact n) ⟨hl.before.trans (g.ordered.antitone ht.2),
    (g.ordered.antitone hn).trans hh.after.le⟩
  exact hm.interval.spacing hm

lemma summed (hab : a ≤ b) (hh : Across g b i) (hl : Across g a j)
    (hm : i ≤ m) (hn : m ≤ n) (ht : n ≤ j+1) :
    4571/10^17*((n:ℝ)-m) ≤ g.contact m-g.contact n ∧
    g.contact m-g.contact n ≤ 4758/10^17*((n:ℝ)-m) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    obtain ⟨h₃,h₄⟩ := H.on_step hab hh hl (n:=n) ⟨by omega,by omega⟩
    push_cast
    constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma many (hd : b-a = 1/10^12) (hh : Across g b i) (hl : Across g a j) :
    i+21 ≤ j := by
  have hab : a ≤ b := by linarith only [hd]
  have he := H.summed hab hh hl le_rfl (Nat.le_succ_of_le (hh.order hl hab)) le_rfl
  have hv : (i:ℝ)+20 < j := by
    push_cast at he
    linarith only [he.2,hh.before,hl.after,hd]
  have hu : i+20 < j := by exact_mod_cast hv
  omega

lemma few (hd : b-a = 1/10^12) (hh : Across g b i) (hl : Across g a j)
    (hm : i ≤ m) (hn : m ≤ j) (hr : g.contact m ≤ b) : j ≤ m+21 := by
  have hab : a ≤ b := by linarith only [hd]
  have he := H.summed hab hh hl hm hn (Nat.le_succ j)
  have hv : (j:ℝ) < m+22 := by linarith only [he.1,hr,hl.before,hd]
  have hu : j < m+22 := by exact_mod_cast hv
  omega

end Strip

end Tidal.Shooting.Moments

end ThreeBody.Space
