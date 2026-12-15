module

public import ThreeBody.SpatialSightExcursion

/-! # Recurring signs of the physical rates in every late period -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
def inward (f : ℝ → Triple3) (i j : Side) (T h : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∃ s ∈ Icc t (t+T), change f i s < -h ∧ h < change f j s

def receding (f : ℝ → Triple3) (T : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∃ s ∈ Icc t (t+T), 0 < change f .AB s ∧ 0 < change f .AC s

variable {i j : Side}
variable (g : Comparison M f X Y W T)
include g

lemma above (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P)
    (hh : h < profileAt W (Y t) k) :
    ∀ᶠ s in atTop, Y t = Y s → h < change f i s := by
  have he := (approximation g hs).eventually (lt_mem_nhds
    (sub_neg.mpr hh))
  filter_upwards [he] with s hu hv
  change h - profileAt W (Y t) k < change f i s - profileAt W (Y s) k at hu
  rw [hv] at hu
  exact (sub_lt_sub_iff_right _).mp hu

lemma below (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P)
    (hh : profileAt W (Y t) k < h) :
    ∀ᶠ s in atTop, Y t = Y s → change f i s < h := by
  have he := (approximation g hs).eventually (gt_mem_nhds
    (sub_pos.mpr hh))
  filter_upwards [he] with s hu hv
  change change f i s - profileAt W (Y s) k < h - profileAt W (Y t) k at hu
  rw [hv] at hu
  exact (sub_lt_sub_iff_right _).mp hu

lemma window {P : ℝ → Prop} (hs : ∀ᶠ s in atTop, Y t = Y s → P s) :
    ∀ᶠ u in atTop, ∃ s ∈ Icc u (u+T), P s := by
  have hp : Function.Periodic Y T := fun u => (g.law.cycle u).2
  obtain ⟨S,hS⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop S] with u hu
  obtain ⟨s,hs,hv⟩ := hp.exists_mem_Ico g.law.duration t u
  exact ⟨s,⟨hs.1,hs.2.le⟩,hS s (hu.trans hs.1) hv⟩

lemma outward : receding f T := by
  obtain ⟨t,ht⟩ := crosses_zero g (unitEdge W)
  have hp (k) : 0 < profileAt W (Y t) k := by
    rw [profileAt,ht,mul_zero,add_zero]
    exact g.leaving
  apply window g (t:=t)
  filter_upwards [above g (i:=.AB) (Flyout.first M) (hp (right M)),
    above g (i:=.AC) (Flyout.second M) (hp (-left M))] with s hb hc he
  exact ⟨hb he,hc he⟩

lemma approach (hi : ∀ P, vector i P = Flyout.offset M P + k • pair P)
    (hj : ∀ P, vector j P = Flyout.offset M P + a • pair P)
    (hh : profileAt W (Y t) k < -h) (hu : h < profileAt W (Y t) a) :
    inward f i j T h := by
  apply window g (t:=t)
  filter_upwards [below g hi hh,above g hj hu] with s hb hc he
  exact ⟨hb he,hc he⟩

end Tidal.Sight

end ThreeBody.Space
