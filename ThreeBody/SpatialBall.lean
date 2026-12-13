module

public import ThreeBody.SpatialDeficit

/-! # The sign of the distance to the unit sphere is preserved -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

lemma linear_sign {f g : ℝ → ℝ} (ht : 0 ≤ T) (hf : 0 ≤ f 0)
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (-(g t * f t)) t) :
    0 ≤ f T := by
  let h : ℝ → ℝ := fun t => g (projIcc 0 T ht t)
  have hc : Continuous h :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s =>
      (projIcc 0 T ht s).property
  let y (t : ℝ) := Real.exp (∫ s in (0:ℝ)..t, h s)
  have hy (t : ℝ) (hh : t ∈ Icc 0 T) : HasDerivAt y (y t * g t) t := by
    have he : h t = g t := by simp only [h,projIcc_of_mem ht hh]
    rw [←he]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).exp
  have hk (t : ℝ) (hh : t ∈ Icc 0 T) : HasDerivAt (fun s => y s * f s) 0 t := by
    convert! (hy t hh).mul (hd t hh) using 1
    ring
  rcases ht.eq_or_lt with h₀|ht'
  · exact h₀ ▸ hf
  obtain ⟨t,_,hh⟩ := exists_hasDerivAt_eq_slope (fun t => y t * f t) (fun _ => 0) ht'
    (fun t hh => (hk t hh).continuousAt.continuousWithinAt)
    (fun t hh => hk t (Ioo_subset_Icc_self hh))
  rw [eq_div_iff (sub_pos.mpr ht').ne',zero_mul,eq_comm,sub_eq_zero] at hh
  have h₀ : 0 < y 0 := Real.exp_pos _
  have ht'' : 0 < y T := Real.exp_pos _
  exact nonneg_of_mul_nonneg_right (hh.symm ▸ mul_nonneg h₀.le hf : 0 ≤ y T * f T) ht''

def signedField (M : Masses) (e k : ℝ) (B : Sphere) := k • sphereField M e B

lemma stay (hv : FlowPiece (signedField M e k) (· ∈ (univ : Set Sphere)) T v)
    (h : sq (v 0) ≤ 1) (ht : 0 ≤ T) : sq (v T) ≤ 1 := by
  apply sub_nonneg.mp
  apply linear_sign (f := fun t => 1 - sq (v t)) (g := fun t => 2*k*chi M e (v t))
    ht (sub_nonneg.mpr h)
  · intro s hs
    exact ((continuousAt_const.mul ((sphere_chi M e _).continuousAt.comp
      (hv s hs).2.continuousAt))).continuousWithinAt
  intro t ht'
  exact (sq_rate (hv t ht').2).const_sub 1

theorem forward_ball (M : Masses) (e k : ℝ) (hx : sq A ≤ 1) :
    ∃ v : ℝ → Sphere, v 0 = A ∧ ∀ t ≥ 0, sq (v t) ≤ 1 ∧
      HasDerivAt v (signedField M e k (v t)) t := by
  have hs (B : Sphere) (_ : B ∈ univ) : ContDiffAt ℝ 1 (signedField M e k) B :=
    (contDiffAt_const (c := k)).smul (sphere_smooth M e B)
  have hh (R : ℝ) (_ : 0 < R) : ∃ K : Set Sphere, IsCompact K ∧ K ⊆ univ ∧
      ∀ {T : ℝ} {v : ℝ → Sphere}, 0 ≤ T → T ≤ R → v 0 = A →
      FlowPiece (signedField M e k) (· ∈ (univ : Set Sphere)) T v → v T ∈ K := by
    refine ⟨Metric.closedBall 0 1,isCompact_closedBall _ _,subset_univ _,?_⟩
    intro t v ht _ h₀ hv
    rw [Metric.mem_closedBall,dist_zero_right]
    exact block_bound (stay hv (by rwa [h₀]) ht)
  obtain ⟨v,h₀,hv⟩ := Escape.global_flow isOpen_univ hs (mem_univ A) hh
  exact ⟨v,h₀,fun t ht =>
    ⟨stay (hv t ht) (by rwa [h₀]) ht,(hv t ht t (right_mem_Icc.mpr ht)).2⟩⟩

end Steps

end ThreeBody.Space
