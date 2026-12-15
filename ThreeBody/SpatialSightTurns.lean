module

public import ThreeBody.SpatialSightObserve
public import ThreeBody.SevenGrid

/-! # Actual local highs and lows of one long distance -/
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
variable {i j : Side} {z : ℝ → ℝ}

lemma interior_maximum (hab : a < b) (hc : Continuous z)
    (hl : 0 < deriv z a) (hr : deriv z b < 0) :
    ∃ s ∈ Ioo a b, IsLocalMax z s := by
  obtain ⟨s,hs,hm,_⟩ := Seven.Plan.interior_minimum (f:=fun t => -z t) hab
    hc.neg.continuousOn (by simpa only [deriv.fun_neg,neg_lt_zero] using hl)
      (by simpa only [deriv.fun_neg,neg_pos] using hr)
  exact ⟨s,hs,by simpa only [neg_neg] using hm.neg⟩

def turning (f : ℝ → Triple3) (i : Side) (T : ℝ) : Prop :=
  ∀ᶠ t in atTop,
    (∃ a ∈ Ioo t (t+2*T), IsLocalMin (distance f i) a ∧ change f i a = 0) ∧
    (∃ b ∈ Ioo t (t+2*T), IsLocalMax (distance f i) b ∧ change f i b = 0)

theorem turns (hc : Continuous (distance f i)) (hv : 0 < T) (hh : 0 < h)
    (hi : inward f i j T h)
    (ho : ∀ᶠ t in atTop, ∃ s ∈ Icc t (t+T), 0 < change f i s) :
    turning f i T := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hi.and ho)
  filter_upwards [eventually_ge_atTop S] with t ht
  obtain ⟨⟨a,ha,ha',_⟩,b,hb,hb'⟩ := hS t ht
  obtain ⟨⟨c,hc',hc'',_⟩,d,hd,hd'⟩ := hS (t+T) (by linarith)
  have hx := ha'.trans (neg_neg_of_pos hh)
  have hy := hc''.trans (neg_neg_of_pos hh)
  have had : a < d := (ha.2.trans hd.1).lt_of_ne (by
    rintro rfl; exact hx.not_ge hd'.le)
  have hbc : b < c := (hb.2.trans hc'.1).lt_of_ne (by
    rintro rfl; exact hy.not_ge hb'.le)
  obtain ⟨u,hu,hm,_⟩ := Seven.Plan.interior_minimum had hc.continuousOn hx hd'
  obtain ⟨v,hv',hn⟩ := interior_maximum hbc hc hb' hy
  exact ⟨⟨u,⟨ha.1.trans_lt hu.1,by linarith only [hd.2,hu.2]⟩,hm,hm.deriv_eq_zero⟩,
    ⟨v,⟨hb.1.trans_lt hv'.1,by linarith only [hc'.2,hv'.2]⟩,hn,hn.deriv_eq_zero⟩⟩

end Tidal.Sight

end ThreeBody.Space
