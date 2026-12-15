module

public import ThreeBody.SpatialPassagePlane

/-! # Necessary speed limits when exactly two distances grow linearly -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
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
namespace Individual

lemma incompatible {i : Side} (ha : far f i) (hb : finite f i) : False := by
  obtain ⟨R,hR⟩ := hb
  obtain ⟨t,ht,hu⟩ := ((ha.eventually (eventually_gt_atTop R)).and hR).exists
  exact ht.not_ge hu

lemma unique_label (hb : far f .AB) (hc : far f .AC)
    (i : Side) (hi : finite f i) : i = .BC := by
  cases i
  · rfl
  · exact (incompatible hb hi).elim
  exact (incompatible hc hi).elim

lemma some_limit {i : Side} (h : fast f i ∨ slow f i) : speedLimit f i := by
  rcases h with ⟨c,_,hc⟩|h
  · exact ⟨c,hc⟩
  exact ⟨0,h⟩

theorem necessary (h : LinearPair f) (hl : Listed f) :
    speedLimit f .AB ∧ speedLimit f .AC := by
  obtain ⟨hx,v,hv,hy,hz⟩ := h
  have growing (i : Side) (hi : Tendsto (fun t => distance f i t/t) atTop (𝓝 v)) :
      far f i := by
    apply (hi.pos_mul_atTop hv tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_mul_cancel₀ _ ht.ne'
  have hb := growing .AB hy
  have hc := growing .AC hz
  rcases hl with hh|⟨hh,_⟩|⟨k,hk,hh⟩|⟨k,hk,hh⟩|hh|hh|⟨_,K,hK⟩
  · exact (incompatible (hh .BC).1 hx).elim
  · exact (incompatible (hh .BC) hx).elim
  · obtain rfl := unique_label hb hc k hk
    exact ⟨some_limit (.inl (hh .AB (by intro h;cases h)).2),
      some_limit (.inl (hh .AC (by intro h;cases h)).2)⟩
  · obtain rfl := unique_label hb hc k hk
    exact ⟨some_limit (.inr (hh .AB (by intro h;cases h)).2),
      some_limit (.inr (hh .AC (by intro h;cases h)).2)⟩
  · exact (incompatible (hh .BC).1 hx).elim
  · exact (incompatible hb (hh .AB)).elim
  obtain ⟨t,ht,hu⟩ := (hK.and_eventually (hb.eventually (eventually_gt_atTop K))).exists
  exact (hu.not_ge (ht .AB)).elim

end Individual

end Tidal.Passage

end ThreeBody.Space
