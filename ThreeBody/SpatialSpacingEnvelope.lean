module

public import ThreeBody.SpatialSpacingProfile

/-! # A uniform cubic ceiling for every launch approaching from above -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {c ε : ℝ} {H : Curve φ} (g : Laws H c)
include g

lemma bound_sequence (b : ℝ) :
    Tendsto (fun n : ℕ => b*(width H n/2)^2 / (H.contact (n+1)-H.tuned)^3)
      atTop (𝓝 (b/c)) := by
  have hc := g.positive
  have hh := (((g.spacing.div_const 2).pow 2).const_mul b).div
    ((lower_offset g).pow 3) (by positivity)
  rw [show b*(2*c/2)^2/c^3=b/c by field_simp] at hh
  refine hh.congr fun n => ?_
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hd := sub_pos.mpr (H.above (n+1))
  simp only [Pi.div_apply]
  field_simp

omit g in
lemma interval_upper {n : ℕ} (hp : 0 < b)
    (hl : H.contact (n+1) ≤ k) (hr : k ≤ H.contact n) (G : Sweep (φ k) k)
    (hb : closest G ≤ b*(H.margin k)^2) :
    closest G / (k-H.tuned)^3 ≤ b*(width H n/2)^2 / (H.contact (n+1)-H.tuned)^3 := by
  have hm : H.margin k ≤ width H n/2 := by
    rw [H.between hl hr,width]
    linarith only [min_le_left (k-H.contact (n+1)) (H.contact n-k),
      min_le_right (k-H.contact (n+1)) (H.contact n-k)]
  have hj := sub_pos.mpr (H.above (n+1))
  have he := sub_le_sub_left hl H.tuned
  exact div_le_div₀ (by positivity) (hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (H.nonnegative k) hm 2) hp.le))
    (by positivity) (pow_le_pow_left₀ hj.le (by linarith only [he]) 3)

/-- A uniform sharp upper bound for all sufficiently close launches on
the side containing infinitely many collisions. -/
theorem right_bound (he : 0 < ε) :
    ∀ᶠ k in 𝓝[>] H.tuned, ∀ G : Sweep (φ k) k,
      closest G / (k-H.tuned)^3 < quadratic H/c+ε := by
  have hc := g.positive
  let b := quadratic H + c*(ε/2)
  have hp : 0 < b := add_pos (quadratic_bounds H g.smooth).1 (by positivity)
  have hb : b/c < quadratic H/c+ε := by
    unfold b
    rw [add_div,mul_div_cancel_left₀ _ hc.ne']
    linarith only [he]
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((bound_sequence g b).eventually (gt_mem_nhds hb))
  have hq := Variation.all_time H g.smooth (by positivity : 0 < c*(ε/2))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (H.above N)),
    hq.filter_mono nhdsWithin_le_nhds] with k hk ht hv G
  have hi : k < H.contact N := ht
  obtain ⟨n,hl,hr⟩ := H.bracket hk (hi.trans_le (H.ordered.antitone (Nat.zero_le _)))
  have hn : N ≤ n := by
    by_contra! h
    exact hi.not_ge ((H.ordered.antitone (Nat.succ_le_of_lt h)).trans hl.le)
  exact (interval_upper hp hl.le hr G (hv G).2).trans_lt (hN n hn)

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
