module

public import ThreeBody.SpaceFlyoutPreciseDecoder

/-! # Rational locations of all changes of the minimizing pass -/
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

def splitAt (i : ℕ) := (estimate i+estimate (i+1))/2

lemma radius_error (H : Focus p k) (h : district n) :
    0 ≤ 2*√(lengthAt F.f (F.date n)) - |measure n p k| ∧
    2*√(lengthAt F.f (F.date n)) - |measure n p k| ≤ 1/10^18 := by
  have hl := pow_le_pow_left₀ (abs_nonneg _) (small_mu F H h) 3
  rw [F.measure_eq] at hl ⊢
  have hh := quadratic (F.peri n)
  exact ⟨sub_nonneg.mpr hh.1, by linarith only [hh.2,hl]⟩

namespace Signal
variable (H : Signal p)
include H

theorem split (hn : n ∈ Icc 19629 19649) :
    |cut (Curve.constant H.one) n-splitAt n| ≤ margin := by
  let g := Curve.constant H.one
  let k := cut g n
  have hk : k ∈ zone := (H.switches n).mpr hn
  obtain ⟨S⟩ := g.pull (zone_allowed hk)
  have q := report g S
  have he : lengthAt S.f (S.date n) = lengthAt S.f (S.date (n+1)) :=
    ((q.compare _ _ (Nat.lt_succ_self n)).2.1).mpr rfl
  obtain ⟨hl,hu⟩ := hn
  have h₁ : district n := by constructor <;> omega
  have h₂ : district (n+1) := by constructor <;> omega
  have hm : Across g k n := ⟨H.fine hk,by omega,(interlace g n).1,(interlace g n).2.le⟩
  have ha := radius_error S (H.focus hk) h₁
  have hb := radius_error S (H.focus hk) h₂
  rw [abs_of_nonpos hm.signs.1,he] at ha
  rw [abs_of_pos hm.signs.2] at hb
  have hc := abs_le.mp (H.signed hk h₁)
  have hd := abs_le.mp (H.signed hk h₂)
  change |k-splitAt n| ≤ margin
  unfold splitAt margin
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

theorem tie_count :
    (zone ∩ Set.range (cut (Curve.constant H.one))).ncard = 21 := by
  let g := Curve.constant H.one
  have he : zone ∩ Set.range (cut g) = cut g '' Icc 19629 19649 := by
    ext k
    constructor
    · rintro ⟨hk,i,rfl⟩
      exact ⟨i,(H.switches i).mp hk,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨(H.switches i).mpr hi,i,rfl⟩
  rw [he,Set.ncard_image_of_injective _ (descending g).injective,
    ←Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc]

end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
