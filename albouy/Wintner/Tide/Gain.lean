module

public import Tide.Ready

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
namespace Ready
variable (d : Route b z R)
include d

lemma advance {a w : TT} (i : R f a) (j : R (δ f) w)
    (c : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), HasDerivAt (a c) (2*(t:ℂ)*w c t) t := by
  obtain ⟨l,h,u⟩ := d.feed i
  filter_upwards [u c,d.unique h j c] with t g k
  rwa [←k]

lemma gain (h : Ready R c p (δ f)) (hp : 0<p) (k : p≠2) :
    Ready R c (max (p-2) 0) f := by
  obtain ⟨A,w,j,l⟩ := h
  obtain ⟨a,i⟩ := d.integral ⟨_,j⟩
  have v := advance d i j c
  have t : Leading (p-1) (fun t=>2*(t:ℂ)*w c t) (2*A) := by
    apply ((show Tendsto _ _ _ from l).const_mul 2).congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
    rw [Ray,Ray,zpow_sub₀ (Complex.ofReal_ne_zero.mpr hx.ne'),zpow_one]
    field_simp [(Complex.ofReal_ne_zero.mpr hx.ne')]
  rcases lt_or_gt_of_ne k with k|k
  · rw [show p-1=0 by omega] at t
    obtain ⟨L,l⟩ := lead_const v t
    rw [show max (p-2) 0=0 by omega]
    exact ⟨L,_,i,l⟩
  rw [show p-1=p-2+1 by omega] at t
  obtain ⟨L,l⟩ := lead_high v (by omega : 0<p-2) t
  rw [max_eq_left (by omega : 0≤p-2)]
  exact ⟨L,_,i,l⟩

lemma pop (hb : b≠0) (n : ℕ) (h : Ready R c p (px^n*f)) : Ready R c p f := by
  induction n with
  | zero => rwa [pow_zero,one_mul] at h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (h.cut d hb)

lemma solve (hb : b≠0) (n : ℕ) (h : Ready R c p (n*f+tick f)) (hp : 0<p) (k : p≠2) :
    Ready R c (max (p-2) 0) f ∧ Ready R c p (δ f) := by
  have t := h.smul d ((ind d).pow d n |>.weaken (q:=0) (by simp))
  have a : Ready R c p (tick (px^n*f)) := by
    rw [tick_mul,tick_monomial,map_natCast]
    convert t using 1
    ring
  have u := pop d hb n ((cut d hb a).gain d hp k)
  refine ⟨u,cut d hb ?_⟩
  change Ready _ _ _ (tick _)
  simpa only [add_sub_cancel_left] using h.sub d ((u.weaken (q:=p) (by omega)).smul d (nat d n))

end Ready

end Tide
