module

public import ThreeBody.SpaceFlyoutPreciseBoundary

/-! # A twenty-two-entry rational predictor for all future times -/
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
def contenders : Set ℕ := Icc 19629 19650

lemma district_of (hn : n ∈ contenders) : district n := by
  obtain ⟨hl,hu⟩ := hn
  constructor <;> omega

def Best (k : ℝ) (n : ℕ) := n ∈ contenders ∧ ∀ m ∈ contenders, score k n ≤ score k m
def Clear (k : ℝ) (n : ℕ) := n ∈ contenders ∧
  ∀ m ∈ contenders, m ≠ n → score k n + 2*margin < score k m

lemma best_exists (k : ℝ) : ∃ n, Best k n := by
  obtain ⟨n,hn,hh⟩ := Finset.exists_min_image (Finset.Icc 19629 19650) (score k)
    ⟨19629,Finset.mem_Icc.mpr ⟨le_rfl,by decide⟩⟩
  exact ⟨n,Finset.mem_Icc.mp hn,fun m hm => hh m (Finset.mem_Icc.mpr hm)⟩

namespace Signal
variable (H : Signal p)
include H

theorem shortlist (hk : k ∈ zone) (ht : Hit F.f t) :
    ∃ n ∈ contenders, t = F.date n ∧
      ∀ i ∈ contenders, score k n ≤ score k i + 2*margin := by
  have h := report (Curve.constant H.one) F
  obtain ⟨n,rfl,hs⟩ := (h.exact t).mp ht
  have hn := H.winners hk hs
  refine ⟨n,hn,rfl,?_⟩
  intro i hi
  by_contra! he
  have h₁ := dist_lt F (district_of hi) (district_of hn) H hk he
  have h₂ := le_time F.f (show 0 ≤ F.date i from (le_trans (by positivity) (h.dates i).1))
  exact h₁.not_ge (ht.2.le.trans h₂)

theorem read_score (hk : k ∈ zone) (hn : Best k n) :
    |2*√(minimum F.f) - score k n| ≤ margin := by
  have h := report (Curve.constant H.one) F
  obtain ⟨t,ht⟩ := h.attained.mpr (H.fine hk).right
  obtain ⟨j,hj,rfl,_⟩ := H.shortlist F hk ht
  have ha := (abs_le.mp (H.approximate F hk (district_of hj))).1
  have hb := (abs_le.mp (H.approximate F hk (district_of hn.1))).2
  have hm := Real.sqrt_le_sqrt (le_time F.f
    (show 0 ≤ F.date n from le_trans (by positivity) (h.dates n).1))
  rw [ht.2] at ha
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hm,hn.2 j hj]

theorem clear (hk : k ∈ zone) (hn : Clear k n) :
    ∀ t, Hit F.f t ↔ t = F.date n := by
  have h := report (Curve.constant H.one) F
  have he : ∀ t, Hit F.f t → t = F.date n := by
    intro t ht
    obtain ⟨j,hj,rfl,hq⟩ := H.shortlist F hk ht
    by_cases ha : j = n
    · exact congrArg F.date ha
    exact (hn.2 _ hj ha).not_ge (hq n hn.1) |>.elim
  obtain ⟨a,ha⟩ := h.attained.mpr (H.fine hk).right
  exact fun t => ⟨he t,fun ht => (ht.trans (he a ha).symm).symm ▸ ha⟩

end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
