module

public import ThreeBody.ObliqueProfile

/-! # The exact divided difference at two almost equal sides -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Profile
variable {ι : Type*} {L : Filter ι} {e y l r : ι → ℝ} {a b : ℝ}

/-- Recover the side from its square without a series for the square root. -/
lemma side_change (he : Tendsto e L (𝓝 0)) (hp : ∀ᶠ i in L, 0 < e i)
    (hl : ∀ᶠ i in L, 0 ≤ l i)
    (h : Tendsto (fun i => (l i^2-1)/e i^2) L (𝓝 a)) :
    Tendsto l L (𝓝 1) ∧ Tendsto (fun i => (l i - 1)/e i^2) L (𝓝 (a/2)) := by
  have hm := ((h.mul (he.pow 2)).add_const 1).sqrt
  norm_num at hm
  have hv : Tendsto l L (𝓝 1) := by
    apply hm.congr'
    filter_upwards [hp,hl] with i he' hli
    rw [div_mul_cancel₀ _ (sq_pos_of_pos he').ne',sub_add_cancel,Real.sqrt_sq hli]
  have ht := h.div (hv.add_const 1) (by norm_num)
  rw [show (1:ℝ)+1 = 2 by norm_num] at ht
  refine ⟨hv,ht.congr' ?_⟩
  filter_upwards [hp,hl] with i he' hli
  have hh : 0 < l i + 1 := by positivity
  simp only [Pi.div_apply]
  field_simp
  ring

/-- This derivative is with respect to squared distances and requires
no separation between the two remote sides. -/
lemma slope_change (he : Tendsto e L (𝓝 0)) (hp : ∀ᶠ i in L, 0 < e i)
    (hl : ∀ᶠ i in L, 0 ≤ l i) (hr : ∀ᶠ i in L, 0 ≤ r i)
    (h₁ : Tendsto (fun i => (l i^2-1)/e i^2) L (𝓝 a))
    (h₂ : Tendsto (fun i => (r i^2-1)/e i^2) L (𝓝 b)) :
    Tendsto (fun i => (cubeSlope (l i) (r i) - 3/2) / e i^2) L
      (𝓝 (-(15/8)*(a+b))) := by
  obtain ⟨hu,hu'⟩ := side_change he hp hl h₁
  obtain ⟨hv,hv'⟩ := side_change he hp hr h₂
  have hx := hu.mul hv
  have hy := (hu'.mul hv).add hv'
  have hn := ((h₁.add hy).add h₂).const_mul 2
  have hd := (((hu.add hv).mul (hy.mul (((hx.pow 2).add hx).add_const 1))).add
    (hu'.add hv')).const_mul 3
  have ht := (hn.sub hd).div
    ((((hu.add hv).mul (hu.pow 3)).mul (hv.pow 3)).const_mul 2) (by norm_num)
  apply Tendsto.congr' _ (show Tendsto _ L (𝓝 (-(15/8)*(a+b))) from by
    convert! ht using 2
    ring)
  filter_upwards [hu.eventually (lt_mem_nhds zero_lt_one),
    hv.eventually (lt_mem_nhds zero_lt_one),hp] with i hu0 hv0 he0
  have hli : 0 < l i := hu0
  have hri : 0 < r i := hv0
  have := add_pos hli hri
  simp only [Pi.div_apply,cubeSlope]
  field_simp
  ring

end Profile

end ThreeBody.Release.Oblique
