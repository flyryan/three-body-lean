module

public import ThreeBody.SideDifference

/-! # A uniform lower comparison for the separation of two sides -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t s c : ℝ} {q v : ℝ → Bodies E}

lemma compare_zero {f g : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hd : ∀ u ∈ Icc 0 T, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ Icc 0 T, 0 ≤ g u) : f 0 ≤ f t :=
  mono_closed (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
    (fun u hu => hg u (Ioo_subset_Icc_self hu))
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem Drop.rate_bound (H : Drop M T q v)
    (h : ∀ u ∈ Icc 0 T, c ≤ s*curvature M (q u) (v u)) (ht : t ∈ Icc 0 T) :
    c*t ≤ s*rate (q t) (v t) := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun w => s*rate (q w) (v w) - c*w)
        (s*curvature M (q u) (v u) - c) u := by
    convert! ((H.rate_deriv hu).const_mul s).sub ((hasDerivAt_id' u).const_mul c) using 1
    ring
  have hw := compare_zero ht hd (fun u hu => sub_nonneg.mpr (h u hu))
  simpa [H.rest,rate_rest] using hw

theorem Drop.gap_bound (H : Drop M T q v)
    (h : ∀ u ∈ Icc 0 T, c ≤ s*curvature M (q u) (v u)) (ht : t ∈ Icc 0 T) :
    s*gap (q 0) + c*t^2/2 ≤ s*gap (q t) := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun w => s*gap (q w) - c*w^2/2) (s*rate (q u) (v u) - c*u) u := by
    convert! ((H.gap_deriv hu).const_mul s).sub
      ((((hasDerivAt_id' u).pow 2).const_mul c).div_const 2) using 1
    norm_num
    ring
  have hw := compare_zero ht hd (fun u hu => sub_nonneg.mpr (H.rate_bound h hu))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div,sub_zero] at hw
  linarith only [hw]

theorem Drop.unique_crossing (H : Drop M T q v)
    (h : ∀ u ∈ Icc 0 T, c ≤ s*curvature M (q u) (v u)) (hc : 0 < c)
    (h₀ : s*gap (q 0) < 0) (hT : 0 < s*gap (q T)) :
    ∃! t : ℝ, t ∈ Ioo 0 T ∧ gap (q t) = 0 := by
  let f := fun u => s*gap (q u)
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivAt f (s*rate (q u) (v u)) u :=
    (H.gap_deriv hu).const_mul s
  have hf : ContinuousOn f (Icc 0 T) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hs : StrictMonoOn f (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf
    rw [interior_Icc]
    intro u hu
    rw [(hd u (Ioo_subset_Icc_self hu)).deriv]
    exact (mul_pos hc hu.1).trans_le (H.rate_bound h (Ioo_subset_Icc_self hu))
  have hn : s ≠ 0 := by intro he; simp [he] at h₀
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo H.time.le hf (show 0 ∈ Ioo (f 0) (f T) from ⟨h₀,hT⟩)
  refine ⟨u,⟨hu,(mul_eq_zero.mp he).resolve_left hn⟩,?_⟩
  intro w hw
  apply hs.injOn (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hu)
  rw [he]
  simp [f,hw.2]

end ThreeBody.Release
