module

public import ThreeBody.VelocityMonotone

/-! # A deadline valid across earlier lineups and binary continuations -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody.Sundman.Arc

variable (C : Arc) {T u i d : ℝ}

theorem anomaly (hu : u ∈ Ioo 0 (2*π)) :
    arctan (C.velocity u/C.l) = π/2-u/2 := by
  have hp : 0 < sin (u/2) := sin_pos_of_pos_of_lt_pi (half_pos hu.1)
    (by linarith only [hu.2])
  have h₁ : sin u = 2*sin (u/2)*cos (u/2) := by
    convert! sin_two_mul (u/2) using 2
    ring
  have h₂ : 1-cos u = 2*sin (u/2)^2 := by
    have hc := cos_two_mul (u/2)
    rw [mul_div_cancel₀ u (two_ne_zero : (2:ℝ) ≠ 0)] at hc
    linarith only [hc,sin_sq_add_cos_sq (u/2)]
  have h : C.velocity u/C.l = tan (π/2-u/2) := by
    rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,velocity,h₁,h₂]
    have := C.speed
    field_simp
  rw [h]
  exact arctan_tan (by linarith only [hu.2]) (by linarith only [hu.1])

theorem reading_exact (hu : u ∈ Ioo 0 (2*π)) :
    C.reading (C.radius u ^ 2) (C.radius u*C.velocity u) = C.elapsed u := by
  have hr := C.radius_pos hu
  have hl := C.speed
  rw [reading,sqrt_sq hr.le,mul_div_cancel_left₀ _ hr.ne',C.anomaly hu,
    C.momentum hu,elapsed]
  field_simp
  ring

theorem reading_le (hu : u ∈ Ioo 0 π) (hi : C.radius u ^ 2 ≤ i)
    (hd : (i+C.radius u^2)*C.velocity u ≤ 2*C.radius u*d) :
    C.reading i d ≤ C.elapsed u := by
  have hu' : u ∈ Ioo 0 (2*π) := ⟨hu.1,by linarith only [hu.2,pi_pos]⟩
  have hv := C.radius_pos hu'
  have hh := (sq_pos_of_pos hv).trans_le hi
  have hp : 0 < C.velocity u :=
    div_pos (mul_pos C.speed (sin_pos_of_pos_of_lt_pi hu.1 hu.2)) (gap_pos hu')
  have hd' : C.radius u*C.velocity u ≤ d := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [hd,mul_le_mul_of_nonneg_right hi hp.le]
  have hw : C.velocity u ≤ d/√i := by
    apply (le_div_iff₀ (sqrt_pos.mpr hh)).mpr
    apply le_of_mul_le_mul_left _ hv
    have hs := sq_nonneg (√i-C.radius u)
    rw [sub_sq,sq_sqrt hh.le] at hs
    linarith only [hd,mul_nonneg hs hp.le]
  have hz := arctan_mono (div_le_div_of_nonneg_right hw C.speed.le)
  rw [← C.reading_exact hu',reading,reading,sqrt_sq hv.le,mul_div_cancel_left₀ _ hv.ne']
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith only [hz]) (div_pos C.axis C.speed).le)
    (div_le_div_of_nonneg_right hd' (sq_nonneg _))

variable {C : Arc} {e : ℝ} {I W K : ℝ → ℝ} {good : ℝ → Prop}
variable (H : Approach T e good I W K)
include H

theorem estimate_le (he : C.e ≤ e)
    (hk : ∀ a ∈ Ioo 0 T, good a → C.k ≤ (K a/2-e)*√(I a))
    (hs : ∀ a ∈ Ioo 0 T, good a → (W a+e*a)^2 ≤ I a*K a)
    {t : ℝ} (ht : t ∈ Ico 0 T) : C.estimate e I W t ≤ T := by
  have hu : (0:ℝ) < min (T-t) (C.elapsed π) :=
    lt_min (sub_pos.mpr ht.2) (C.elapsed_pos pi_pos)
  obtain ⟨u,hu',ha⟩ := intermediate_value_Ioo pi_pos.le C.elapsed_cont.continuousOn
    (show min (T-t) (C.elapsed π)/2 ∈ Ioo (C.elapsed 0) (C.elapsed π) from
      ⟨by rw [elapsed_zero]; exact half_pos hu,
       (half_lt_self hu).trans_le (min_le_right _ _)⟩)
  have hu'' : C.elapsed u < T-t := ha.trans_lt ((half_lt_self hu).trans_le (min_le_left _ _))
  have hx : C.Reach T u := ⟨⟨hu'.1,by linarith only [hu'.2,pi_pos]⟩,
    hu''.le.trans (sub_le_self _ ht.1)⟩
  have hh := J_nonneg H he hk hx
  unfold J at hh
  have hb := C.reading_le (d := -(W (C.time T u)+e*C.time T u)) hu'
    (compare H he hk hx) (by linarith only [hh])
  refine (estimate_mono H he hk hs ht hx.physical
    (by unfold Arc.time; linarith only [hu''])).trans ?_
  change C.time T u + _ ≤ T
  exact (add_le_add_right hb _).trans_eq (sub_add_cancel _ _)

end ThreeBody.Sundman.Arc
