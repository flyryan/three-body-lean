module

public import ThreeBody.SpatialSmoothLate

/-! # Uniform bounds near the tuned velocity for all late passes -/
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

lemma bounded_distance {h j r d δ : ℝ} (hr : Peri h j r) (he : d*δ = j) :
    d^2/4*δ^2 ≤ r ∧ r ≤ (d^2/4 + d^2*j^2/15)*δ^2 := by
  subst j
  constructor
  · linarith only [hr.range.1]
  linarith only [hr.correction.2]

variable (H : Curve φ)

def response := deriv (finalSpin φ) H.tuned
def quadratic := (response H)^2/4

def gain (u : ℝ × ℕ) :=
  factor (passSpin φ u.2) (response H) u.1 (H.contact u.2)

theorem gain_tends (hv : ContDiffAt ℝ 1 φ H.tuned) :
    Tendsto (gain H) (𝓝 H.tuned ×ˢ (atTop : Filter ℕ)) (𝓝 (response H)) := by
  let l := 𝓝 H.tuned ×ˢ (atTop : Filter ℕ)
  have h : Tendsto Prod.fst l (𝓝 H.tuned) := tendsto_fst
  have g : Tendsto Prod.snd l atTop := tendsto_snd
  let q := fun u : ℝ × ℕ => factor (finalSpin φ) (response H) u.1 (H.contact u.2)
  have hq : Tendsto q l (𝓝 (response H)) :=
    factor_limit (derivative H H.aims.small hv) h (H.accumulates.comp g)
  have he : Tendsto (fun u => gain H u - q u) l (𝓝 0) := by
    apply squeeze_zero_norm' _ ((width_grows.comp g).const_div_atTop 4)
    filter_upwards [h.eventually (interior H.aims.small)] with u h
    rw [Real.norm_eq_abs]
    exact factor_error H u.2 _ h (H.index _).1
  simpa only [sub_add_cancel,zero_add] using he.add hq

lemma gain_eq (k : ℝ) (n : ℕ) :
    gain H (k,n)*(k-H.contact n) = passSpin φ n k := by
  rw [gain,factor_apply]
  simp only [passSpin,(H.index n).2,sub_zero]

theorem uniform_tail (hv : ContDiffAt ℝ 1 φ H.tuned) (he : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ k in 𝓝 H.tuned, ∀ n ≥ N, ∀ G : Sweep (φ k) k,
      (quadratic H-ε)*(k-H.contact n)^2 ≤ lengthAt G.f (G.date n) ∧
        lengthAt G.f (G.date n) ≤ (quadratic H+ε)*(k-H.contact n)^2 := by
  have hg := gain_tends H hv
  have hs := (hg.pow 2).div_const 4
  have hd := hg.mul (tendsto_fst.sub (H.accumulates.comp tendsto_snd))
  rw [sub_self,mul_zero] at hd
  have ht := hs.add (((hg.pow 2).mul (hd.pow 2)).div_const 15)
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_div,add_zero] at ht
  have hh := (hs.eventually (lt_mem_nhds (sub_lt_self _ he))).and
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp hh
  obtain ⟨N,hN⟩ := eventually_atTop.1 hq
  refine ⟨N,hp.mono ?_⟩
  intro k hk n hn G
  have h₁ := h hk (hN _ hn)
  have h₂ : gain H (k,n)*(k-H.contact n) = G.reading n :=
    (gain_eq H _ _).trans (G.measure_eq n)
  have hu := bounded_distance (G.peri n) h₂
  refine ⟨(mul_le_mul_of_nonneg_right h₁.1.le (sq_nonneg _)).trans hu.1,
    hu.2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  rw [←h₂]
  exact h₁.2.le

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
