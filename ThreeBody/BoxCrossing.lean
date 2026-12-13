module

public import ThreeBody.BoxCurvature

/-! # An explicit, kernel-checked side exchange

The base endpoints are (-3,0) and (3,0), and the apex is (-10⁻⁹,4).
Masses are 1, 2, 3 in apex, left, right order, with G = 1.
-/
@[expose] public section
noncomputable section
open Set Metric
open scoped NNReal
namespace ThreeBody.Release.Box
open ThreeBody.Uniform
open Scalene (Plane)
variable {q v : ℝ → Bodies Plane}

theorem motion :
    ∃ q v : ℝ → Bodies Plane, q 0 = start ∧ Drop masses (1/1000) q v ∧
      ∀ t ∈ Icc 0 (1/1000), (q t,v t) ∈ region := by
  have hc (z : State Plane) (h : z ∈ region) : ContDiffAt ℝ 1 (field masses) z :=
    field_smooth masses (rank h)
  have hb (z : State Plane) (h : z ∈ region) : ‖field masses z‖ ≤ ((1/2:ℝ≥0):ℝ) := by
    simpa using field_bound h
  obtain ⟨z,hz,h⟩ := confined (T := 1/1000) (U := 3/2000) (by norm_num)
    (by norm_num) hc hb (by norm_num [radius_val,small_val]) initial
  exact ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst hz,
    ⟨by norm_num,congrArg Prod.snd hz,fun t ht => rank (h t ht).1,
      fun t ht => (h t ht).2.fst,fun t ht => (h t ht).2.snd⟩,fun t ht => (h t ht).1⟩

theorem enclosure (H : Drop masses (1/1000) q v) (h₀ : q 0 = start)
    (h : ∀ u ∈ Icc 0 (1/1000), (q u,v u) ∈ region) {t : ℝ} (ht : t ∈ Icc 0 (1/1000)) :
    gap (q t) ∈ Icc (-12/10^9+4/100*t^2) (-12/10^9+17/200*t^2) := by
  have hl := H.gap_bound (s := 1) (c := 8/100)
    (fun u hu => by rw [one_mul]; exact (bending (h u hu)).1) ht
  have hh := H.gap_bound (s := -1) (c := -17/100)
    (fun u hu => by linarith only [(bending (h u hu)).2]) ht
  rw [h₀,gap_initial] at hl hh
  constructor <;> linarith only [hl,hh]

/-- There is exactly one time in the full observed interval at which
the two arms tie. The displayed bounds are strict rational inequalities. -/
theorem example_crossing :
    ∃ q v : ℝ → Bodies Plane, q 0 = start ∧ Drop masses (1/1000) q v ∧
      (∀ t ∈ Icc 0 (1/1000), d12 (q t) < d23 (q t) ∧ d13 (q t) < d23 (q t)) ∧
      d12 (q 0) < d13 (q 0) ∧ d13 (q (1/1000)) < d12 (q (1/1000)) ∧
      ∃ t ∈ Ioo (375/10^6) (548/10^6), d12 (q t) = d13 (q t) ∧
        0 < rate (q t) (v t) ∧
        ∀ u ∈ Icc 0 (1/1000), d12 (q u) = d13 (q u) → u = t := by
  obtain ⟨q,v,h₀,H,h⟩ := motion
  have hneg : gap (q 0) < 0 := by rw [h₀,gap_initial];norm_num
  have hpos : 0 < gap (q (1/1000)) := by
    linarith only [(enclosure H h₀ h (right_mem_Icc.mpr H.time.le)).1]
  have hc (u : ℝ) (hu : u ∈ Icc 0 (1/1000)) :
      8/100 ≤ 1*curvature masses (q u) (v u) := by
    simpa using (bending (h u hu)).1
  obtain ⟨t,⟨ht,he⟩,hu⟩ := H.unique_crossing hc (by norm_num)
    (by simpa using hneg) (by simpa using hpos)
  have hh := enclosure H h₀ h (Ioo_subset_Icc_self ht)
  have hw : t ∈ Ioo (375/10^6) (548/10^6) := by
    constructor
    · by_contra! hn
      linarith only [hh.2,he,pow_le_pow_left₀ ht.1.le hn 2]
    by_contra! hn
    linarith only [hh.1,he,pow_le_pow_left₀ (by norm_num) hn 2]
  have hr := H.rate_bound hc (Ioo_subset_Icc_self ht)
  refine ⟨q,v,h₀,H,?_,sub_neg.mp hneg,sub_pos.mp hpos,t,hw,sub_eq_zero.mp he,
    by linarith only [hr,ht.1],?_⟩
  · intro u hx
    simpa only [Extreme,one_mul,sub_pos] using longest (h u hx)
  intro u hx hu'
  have hz : gap (q u) = 0 := sub_eq_zero.mpr hu'
  apply hu
  refine ⟨⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,hz⟩
  · rintro rfl; exact hneg.ne hz
  · intro heq;rw [heq] at hz;exact hpos.ne' hz

end ThreeBody.Release.Box
