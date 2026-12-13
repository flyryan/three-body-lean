module

public import ThreeBody.InfiniteTime
public import ThreeBody.NoReturn

/-! # A test for staying near the straight paths predicted by the starting velocities -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

def coast (Q V : Bodies E) (s : ℝ) := Q+s • V

theorem coast_deriv (Q V : Bodies E) (s : ℝ) : HasDerivAt (coast Q V) V s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const V).const_add Q

variable {k ε : ℝ}

lemma Arrival.coast_bound (H : Arrival M T q v) (ht : t ∈ Icc 0 T)
    (ha : ∀ s ∈ Ico 0 t, ‖M.accel (q s)‖ ≤ k) :
    ‖q t - coast (q 0) (v 0) t‖ ≤ k/2*t^2 := by
  have hsub : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht.2
  have hv (u : ℝ) (hu : u ∈ Ico 0 t) : ‖v u-v 0‖ ≤ k*u := by
    have hs : Icc 0 u ⊆ Ico 0 t := fun _ h => ⟨h.1,h.2.trans_lt hu.2⟩
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := v) (a := 0) (b := u)
      (fun _ hh => (H.newton _ (hsub (hs hh))).continuousAt.continuousWithinAt)
      (fun _ hh => (H.newton _ (hsub (hs (Ico_subset_Icc_self hh)))).hasDerivWithinAt)
      (fun _ hh => ha _ (hs (Ico_subset_Icc_self hh))) u (right_mem_Icc.mpr hu.1)
    rwa [sub_zero] at h
  have hb (s : ℝ) : HasDerivAt (fun u => k/2*u^2) (k*s) s := by
    convert! ((hasDerivAt_id' s).pow 2).const_mul (k/2) using 1
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    ((H.continuous.mono (Icc_subset_Icc le_rfl ht.2)).sub
      (fun _ _ => (coast_deriv _ _ _).continuousAt.continuousWithinAt))
    (fun u hu => ((H.speed u (hsub hu)).sub (coast_deriv _ _ _)).hasDerivWithinAt)
    (by simp [coast]) (fun u _ => (hb u).continuousAt.continuousWithinAt)
    (fun u _ => (hb u).hasDerivWithinAt) hv (right_mem_Icc.mpr ht.1)

theorem Arrival.coast_tube (H : Arrival M T q v) (he : 0 < ε) (hk : 0 ≤ k)
    (hs : k/2*T^2 < ε)
    (ha : ∀ s ∈ Ico 0 T, ∀ P, ‖P-coast (q 0) (v 0) s‖ < ε → ‖M.accel P‖ ≤ k) :
    ∀ t ∈ Icc 0 T, ‖q t-coast (q 0) (v 0) t‖ < ε := by
  let f := fun u => ‖q u-coast (q 0) (v 0) u‖ - ε
  have hc : ContinuousOn f (Icc 0 T) := (H.continuous.sub
    (fun _ _ => (coast_deriv _ _ _).continuousAt.continuousWithinAt)).norm.sub continuousOn_const
  intro t ht
  by_contra! hh
  have h₀ : f 0 < 0 := by simpa [f,coast] using he
  have ht' : 0 < t := ht.1.lt_of_ne (by rintro rfl;exact h₀.not_ge (sub_nonneg.mpr hh))
  obtain ⟨s,hu,hf,hb,_⟩ := first_upcrossing ht' h₀ (show 0 ≤ f t from sub_nonneg.mpr hh)
    (hc.mono (Icc_subset_Icc le_rfl ht.2))
  have hw := hu.2.trans ht.2
  have h := H.coast_bound ⟨hu.1.le,hw⟩
    (fun a ha' => ha _ ⟨ha'.1,ha'.2.trans_le hw⟩ _ (sub_neg.mp (hb a ha')))
  have h' := h.trans_lt ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu.1.le hw 2) (div_nonneg hk (by norm_num))).trans_lt hs)
  exact (sub_neg.mpr h').ne hf

end ThreeBody.Release
