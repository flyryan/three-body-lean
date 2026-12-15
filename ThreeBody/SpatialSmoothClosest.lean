module

public import ThreeBody.SpatialSmoothUniform

/-! # Eliminating the early passes when the launch approaches its limit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

open BoundedPair (lengthAt)
variable (H : Curve φ)

def closest (G : Sweep p k) := sInf (lengthAt G.f '' Ici 0)

lemma closes (G : Sweep p k) (ht : 0 ≤ t) : closest G ≤ lengthAt G.f t := by
  unfold closest
  refine csInf_le ?_ ⟨t,ht,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact norm_nonneg _

lemma quadratic_bounds (hv : ContDiffAt ℝ 1 φ H.tuned) :
    0 < quadratic H ∧ quadratic H ≤ 1 := by
  have hh : 159/160 ≤ response H ∧ response H ≤ 161/160 :=
    positive_response H H.aims.small hv
  have hp : 0 < response H := lt_of_lt_of_le (by norm_num) hh.1
  unfold quadratic
  exact ⟨by positivity,by linarith only [pow_le_pow_left₀ hp.le hh.2 2]⟩

/-- Any fixed finite set of early passes is separated from the tuned launch. -/
lemma early (N : ℕ) :
    ∀ᶠ k in 𝓝 H.tuned, ∀ n ≤ N, 3*H.margin k < |k-H.contact n| := by
  have hs : Tendsto (fun k => (4:ℝ)*|k-H.tuned|) (𝓝 H.tuned) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 H.tuned) (𝓝 H.tuned)).sub_const H.tuned).abs.const_mul 4
  filter_upwards [hs.eventually (gt_mem_nhds (sub_pos.mpr (H.above N)))] with k hk n hn
  have hi := H.ordered.antitone hn
  linarith only [hk,hi,H.margin_limit k,le_abs_self (k-H.tuned),neg_le_abs (k-H.contact n)]

variable {N : ℕ} {α β : ℝ}

lemma floor_early (G : Sweep (φ k) k) (ha : α ≤ 1)
    (he : ∀ n ≤ N, 3*H.margin k < |k-H.contact n|)
    (hl : ∀ n ≥ N, α*(k-H.contact n)^2 ≤ lengthAt G.f (G.date n)) :
    α*(H.margin k)^2 ≤ closest G := by
  have hw : α*(H.margin k)^2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) ha).trans (pow_le_one₀
      (H.nonnegative k) (H.margin_bound G.trial.small))
  have hp (n : ℕ) : α*(H.margin k)^2 ≤ lengthAt G.f (G.date n) := by
    rcases le_total n N with hn|hn
    · have h₁ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
        (H.nonnegative k)) (he n hn).le 2
      rw [sq_abs] at h₁
      linarith only [h₁,(H.pass G n).1,mul_le_mul_of_nonneg_right ha (sq_nonneg (H.margin k)),
        sq_nonneg (H.margin k)]
    by_cases h : 0 ≤ α
    · have hi := pow_le_pow_left₀ (H.nonnegative k) (H.margin_pass k n) 2
      rw [sq_abs] at hi
      exact (mul_le_mul_of_nonneg_left hi h).trans (hl n hn)
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg _)).trans (norm_nonneg _)
  refine le_csInf ⟨_,0,le_rfl,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact G.minimize hw hp ht

lemma upper_late (G : Sweep (φ k) k)
    (he : ∀ n ≤ N, 3*H.margin k < |k-H.contact n|)
    (hu : ∀ n ≥ N, lengthAt G.f (G.date n) ≤ β*(k-H.contact n)^2) :
    closest G ≤ β*(H.margin k)^2 := by
  have h n hn := (closes G (G.date_pos n).le).trans (hu n hn)
  obtain ⟨w,hw,hq⟩ := H.nearest k
  rw [hq,sq_abs]
  rcases hw with hw|⟨n,rfl⟩
  · rw [show w = H.tuned from hw]
    exact ge_of_tendsto (((H.accumulates.const_sub k).pow 2).const_mul β)
      ((eventually_ge_atTop N).mono h)
  apply h
  by_contra! hn
  linarith only [he n hn.le,hq,H.nonnegative k]

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
