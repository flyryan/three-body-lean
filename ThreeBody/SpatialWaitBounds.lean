module

public import ThreeBody.SpatialWaitVisits

/-! # Translate one physical visit into a velocity interval -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {i n N K : ℕ}

lemma small_enough (H : Curve φ) (c : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), level H c h ≤ 1 := by
  have he : Tendsto (fun h : ℝ => level H c h) (𝓝[>] 0) (𝓝 0) := by
    simpa [level] using (hsmall.pow 6).const_mul (quadratic H*c^2)
  exact (he.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le

lemma outer (g : Laws H c) (hh : 0 < h) (hk : k ∈ hit φ i (level H c h)) :
    |k-H.contact i| ≤ 3*c*h^3 := by
  obtain ⟨F⟩ := H.pull hk.1
  have hl := (H.pass F i).1.trans_lt ((iff_hit F).mp hk)
  have hu := (quadratic_bounds H g.smooth).2
  have hc := g.positive
  by_contra! hf
  have hq := pow_le_pow_left₀ (by positivity) hf.le 2
  rw [sq_abs] at hq
  unfold level at hl
  nlinarith only [hq,hl,mul_le_mul_of_nonneg_right hu (show 0 ≤ c^2*h^6 by positivity),
    show 0 ≤ c^2*h^6 by positivity]

lemma inside_pass (g : Laws H c) (hh : 0 < h) (he : 0 < ε)
    (hm : (quadratic H+ε)*a^6 < quadratic H) (hs : |k| ≤ 1/100)
    (hu : ∀ G : Sweep (φ k) k, lengthAt G.f (G.date i) ≤ (quadratic H+ε)*(k-H.contact i)^2)
    (hk : |k-H.contact i| ≤ c*(a*h)^3) : k ∈ hit φ i (level H c h) := by
  have hc := g.positive
  have hq := (quadratic_bounds H g.smooth).1
  obtain ⟨G⟩ := H.pull hs
  refine (iff_hit G).mpr ((hu G).trans_lt ?_)
  have hw := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at hw
  calc
    _ ≤ (quadratic H+ε)*(c*(a*h)^3)^2 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (quadratic H+ε)*a^6*(c^2*h^6) := by ring
    _ < quadratic H*(c^2*h^6) := mul_lt_mul_of_pos_right hm (by positivity)
    _ = level H c h := by unfold level;ring

lemma outside_pass (g : Laws H c) (hb : 1 < b) (hh : 0 < h) (he : ε < quadratic H)
    (hm : quadratic H < (quadratic H-ε)*b^6)
    (hl : ∀ G : Sweep (φ k) k, (quadratic H-ε)*(k-H.contact i)^2 ≤ lengthAt G.f (G.date i))
    (hk : k ∈ hit φ i (level H c h)) : |k-H.contact i| ≤ c*(b*h)^3 := by
  have hc := g.positive
  have hb' := zero_lt_one.trans hb
  have hq := sub_pos.mpr he
  obtain ⟨G⟩ := H.pull hk.1
  by_contra! hf
  refine ((iff_hit G).mp hk).not_ge ?_
  have hd := pow_le_pow_left₀ (by positivity) hf.le 2
  rw [sq_abs] at hd
  calc
    level H c h = quadratic H*(c^2*h^6) := by unfold level;ring
    _ ≤ (quadratic H-ε)*b^6*(c^2*h^6) := mul_le_mul_of_nonneg_right hm.le (by positivity)
    _ = (quadratic H-ε)*(c*(b*h)^3)^2 := by ring
    _ ≤ (quadratic H-ε)*(k-H.contact i)^2 := mul_le_mul_of_nonneg_left hd hq.le
    _ ≤ _ := hl G

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
