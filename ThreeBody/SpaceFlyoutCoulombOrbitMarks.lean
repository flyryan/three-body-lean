module

public import ThreeBody.SpaceFlyoutCoulombOrbitSelect

/-! # Extracting the exterior mass combination in the presence of drift -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

open Ejection.Cycle (masses)
open Inertia (Reading Fate Mode Report Listed Named Shows Facts Pace Distances)
local notation "rot" => Ejection.Cycle.next
variable {m : Mode} {Q' V' : Triple3} {U' : E}

open BinaryEnd (Prediction RadiusLaw Decode)
open Inertia (BoundMark DriftMark marker UnboundedTrace)
variable {δ' θ' : ℝ}
open Inertia (Logarithmic Fractional Scaled Quadratic)

/-- This allows a linear bias, a constant offset and vanishing noise. -/
structure Sample (h : ℝ) (p q : ℝ → ℝ) : Prop where
  agree : Agree h p q
  secular : Logarithmic (fun t => p t-q t) 0 0

lemma Sample.drift (hh : 0 < h)
    (he : Tendsto (fun t => p t-q t-a*t) atTop (𝓝 b)) : Sample h p q := by
  refine ⟨Agree.drift hh he,?_⟩
  have hl := ((he.div_atTop tendsto_id).add_const a).div_atTop
    (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp := Real.log_pos ht
  have he' : 0 < t := zero_lt_one.trans ht
  rw [id_eq]
  field_simp
  ring

lemma Sample.exact (hh : 0 < h) (he : p =ᶠ[atTop] q) : Sample h p q := by
  apply Sample.drift (a:=0) (b:=0) hh
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with t ht
  simp [ht]

def Outer (p : ℝ → ℝ) (k : ℝ) :=
  (∃ a > 0, ∃ b > 0, Logarithmic p a b ∧ a*b^2=k) ∨ Fractional p 0 ((9/2)^2*k)

lemma Outer.unique (x : Outer p a) (y : Outer p b) : a=b := by
  rcases x with ⟨_,hu,_,_,hx,he⟩|hx <;> rcases y with ⟨_,hv,_,_,hy,hm⟩|hy
  · obtain ⟨rfl,rfl⟩ := hx.unique hy
    exact he.symm.trans hm
  · exact (hu.ne' (hx.leading.unique hy.leading)).elim
  · exact (hv.ne (hx.leading.unique hy.leading)).elim
  exact mul_left_cancel₀ (by norm_num : (9/2:ℝ)^2 ≠ 0) (hx.unique hy).2

lemma Outer.transfer (x : Outer q k) (g : Sample h p q) : Outer p k := by
  have ht := g.secular
  rcases x with ⟨a,ha,b,hb,hq,he⟩|hq
  · refine Or.inl ⟨a,ha,b,hb,?_,he⟩
    unfold Logarithmic at ht hq ⊢
    have hh := hq.add ht
    rw [add_zero] at hh
    exact hh.congr fun _ => by ring
  right
  exact (Scaled.add_small (show Scaled (fun t => q t-0*t^2) _ from hq)
    (show Scaled (fun t => p t-q t-0*t^2) 0 from ht.small)).congr fun _ => by ring

lemma exterior_of_tag (j : UnboundedTrace M p m) (he : Listed M N)
    (hi : PairTag N.m₁ W f m) : Outer p (marker N) := by
  cases j with
  | bound k g =>
    rcases hi with ⟨h,_⟩|⟨h,_⟩
    · injection h with h₁
      rw [←(k.relative he).marker_label.mpr h₁]
      exact Or.inl g
    · contradiction
  | drift k g =>
    rcases hi with ⟨h,_⟩|⟨h,_⟩
    · contradiction
    injection h with h₁
    rw [←(k.relative he).marker_label.mpr h₁]
    exact Or.inr g
  | _ => rcases hi with ⟨h,_⟩|⟨h,_⟩ <;> contradiction

end Echo

end Tidal.LongRange

end ThreeBody.Space
