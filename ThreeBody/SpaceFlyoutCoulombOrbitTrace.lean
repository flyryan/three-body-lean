module

public import ThreeBody.SpaceFlyoutCoulombOrbitPrediction

/-! # A common scalar Kepler law for regular, circular and radial displacement -/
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

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
/-- An unscaled eccentric anomaly and a mean phase, both in radians. -/
structure RadiusLaw (a ω δ θ : ℝ) (q : ℝ → ℝ) : Prop where
  axis : 0 < a
  motion : 0 < ω
  ecc : δ ∈ Icc (0:ℝ) 1
  solve : ∀ t, ∃ u : ℝ, u-δ*sin u = ω*t+θ ∧ q t = a*(1-δ*cos u)

namespace RadiusLaw
variable (z₀ : RadiusLaw a ω δ θ q)
include z₀


lemma exact_at (he : u-δ*sin u = ω*t+θ) : q t = a*(1-δ*cos u) := by
  obtain ⟨v,hv,hq⟩ := z₀.solve t
  have strict : StrictMono (fun x => x-δ*sin x) := by
    intro x y h
    have hm := RadialPhase.mean_strict h
    unfold RadialPhase.mean at hm
    by_cases h₀ : δ = 0
    · simpa only [h₀,zero_mul,sub_zero] using h
    linarith only [mul_lt_mul_of_pos_left hm (lt_of_le_of_ne z₀.ecc.1 (Ne.symm h₀)),
      mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr z₀.ecc.2)]
  rw [show u = v from strict.injective (he.trans hv.symm)]
  exact hq

lemma reaches (u : ℝ) : q ((u-δ*sin u-θ)/ω) = a*(1-δ*cos u) :=
  z₀.exact_at (by rw [mul_div_cancel₀ _ z₀.motion.ne',sub_add_cancel])

lemma bounds (t : ℝ) : a*(1-δ) ≤ q t ∧ q t ≤ a*(1+δ) := by
  obtain ⟨u,_,hu⟩ := z₀.solve t
  rw [hu]
  constructor <;> apply mul_le_mul_of_nonneg_left _ z₀.axis.le <;>
    linarith only [mul_le_mul_of_nonneg_left (cos_le_one u) z₀.ecc.1,
      mul_le_mul_of_nonneg_left (neg_one_le_cos u) z₀.ecc.1]

lemma range_eq : range q = Icc (a*(1-δ)) (a*(1+δ)) := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact z₀.bounds t
  intro y hy
  rcases z₀.ecc.1.eq_or_lt with h|h
  · rw [←h,sub_zero,add_zero,mul_one] at hy
    have he := z₀.reaches 0
    exact ⟨_,he.trans (by rw [←h,zero_mul,sub_zero,mul_one]; exact le_antisymm hy.1 hy.2)⟩
  let v := (a-y)/(a*δ)
  have hd := mul_pos z₀.axis h
  have ha : -1 ≤ v := (le_div_iff₀ hd).mpr (by linarith only [hy.2])
  have hb : v ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hy.1])
  refine ⟨_,(z₀.reaches (arccos v)).trans ?_⟩
  rw [Real.cos_arccos ha hb]
  have hx := z₀.axis
  unfold v
  field_simp
  ring

lemma scale_by (hb : 0 < b) : RadiusLaw (b*a) ω δ θ (fun t => b*q t) := by
  refine ⟨mul_pos hb z₀.axis,z₀.motion,z₀.ecc,fun t => ?_⟩
  obtain ⟨u,hu,hq⟩ := z₀.solve t
  exact ⟨u,hu,by rw [hq,mul_assoc]⟩

lemma varied : (∃ t s, q t ≠ q s) ↔ 0 < δ := by
  constructor
  · rintro ⟨t,s,h⟩
    by_contra! he
    have ht := z₀.bounds t
    have hs := z₀.bounds s
    exact h (by linarith only [ht.1,ht.2,hs.1,hs.2,mul_nonpos_of_nonneg_of_nonpos z₀.axis.le he])
  · intro he
    have ha : a*(1-δ) < a*(1+δ) := mul_lt_mul_of_pos_left (by linarith) z₀.axis
    have hh := z₀.range_eq
    obtain ⟨s,hs⟩ := (show a*(1-δ) ∈ range q by rw [hh];exact left_mem_Icc.mpr ha.le)
    obtain ⟨t,ht⟩ := (show a*(1+δ) ∈ range q by rw [hh];exact right_mem_Icc.mpr ha.le)
    exact ⟨s,t,by rw [hs,ht];exact ha.ne⟩

end RadiusLaw

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
