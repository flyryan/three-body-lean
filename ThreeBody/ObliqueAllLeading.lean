module

public import ThreeBody.ObliqueEarlyClock

/-! # The isolated two-body time limit for every starting angle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B

lemma elapsed_rate :
    Tendsto (fun i => (p i).a (x i)*(rate (p i) s 0 (x i)-1)) L (𝓝 0) := by
  have hh := ((B.remove_scale B.bend_err).sub
    ((B.remove_scale (B.Q_power 2)).const_mul s)).div ((B.Q_lim.pow 2).const_mul s)
      (mul_ne_zero B.strength.ne' (pow_ne_zero 2 B.q_pos.ne'))
  rw [mul_zero,sub_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [B.stable,B.interior] with i N ht
  have hp : 0 < Q (p i) s (x i) := (by norm_num : (0:ℝ)<1/4).trans_le (N.Q_floor ht)
  have hs := N.strength
  rw [Pi.div_apply,rate,pow_zero,mul_one,zero_add]
  field_simp
  ring

end Pin

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

variable {x : ι → ℝ}

lemma early_elapsed (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) : Tendsto (fun i =>
    Power.elapsed.clock s ((p i).u (x i)) - x i) L (𝓝 0) := by
  apply A.weighted_test (y := fun i t => Power.elapsed.clock s ((p i).u t) - t)
    (dy := fun i t => rate (p i) s 0 t - 1) hx
  · filter_upwards [A.band] with i N
    exact ⟨((Power.elapsed.clock_cont A.strength).comp_continuousOn N.uc).sub
      (continuousOn_id' _),fun t ht => (N.along Power.elapsed ht).sub (hasDerivAt_id' t),
      by simp [N.rest,Power.Kernel.clock_zero]⟩
  intro w hw
  apply A.by_angle
  intro l c hl B
  apply B.by_pin (hw.filter_mono hl)
  exact fun _ _ _ _ _ _ N => N.elapsed_rate

lemma early_error (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => (x i - (p i).T)/(p i).ε^3) L (𝓝 0) := by
  have hh : Tendsto (fun i => (p i).ε^9) L (𝓝 0) := by simpa using A.thin.pow 9
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.thin_pos,hx] with i he ht
  rw [Function.comp_apply,abs_div,abs_of_pos (pow_pos he 3),div_le_iff₀ (pow_pos he 3)]
  exact ht.time.trans_eq (by ring)

theorem time_limit : Tendsto (fun i => (p i).T) L (𝓝 (π/(2*√(2*s)))) := by
  obtain ⟨x,hx⟩ := A.select_probe
  have ht := (Power.elapsed.clock_limit A.strength).comp (A.speed_top hx)
  have hu := ht.sub (A.early_elapsed (hx.mono fun _ h => h.inside))
  have hv := hu.sub ((A.early_error hx).mul A.thin_cube)
  rw [Power.time_value A.strength,sub_zero,zero_mul,sub_zero] at hv
  apply hv.congr'
  filter_upwards [A.thin_pos] with i h
  rw [Function.comp_apply,sub_sub_cancel,div_mul_cancel₀ _ (pow_pos h 3).ne',sub_sub_cancel]

end Window

end ThreeBody.Release.Oblique
