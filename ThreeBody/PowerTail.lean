module

public import ThreeBody.PowerTime

/-! # Quantitative control of the omitted Kepler tail -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

variable {n : ℕ} {s v : ℝ}

namespace Kernel
variable (K : Kernel n)

lemma clock_le (hs : 0 < s) (v : ℝ) : K.clock s v ≤ K.value s := by
  have hm : Monotone (K.clock s) := by
    apply monotone_of_deriv_nonneg (fun z => (K.clock_deriv hs z).differentiableAt)
    intro z
    rw [(K.clock_deriv hs z).deriv]
    positivity
  exact ge_of_tendsto (K.clock_limit hs) ((eventually_ge_atTop v).mono fun _ h => hm h)

lemma deriv_bound (n : ℕ) (hs : 0 < s) (hv : 0 < v) :
    1 / (s * (1 + v^2/(2*s))^(n+2)) ≤ 4*s / v^4 := by
  have hh : 1 ≤ 1 + v^2/(2*s) := le_add_of_nonneg_right (by positivity)
  have hd := pow_le_pow_right₀ hh (show 2 ≤ n+2 by omega)
  have hi := (pow_le_pow_left₀ (by positivity : 0 ≤ v^2/(2*s))
    (le_add_of_nonneg_left zero_le_one) 2).trans hd
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = 4*s * (s * (v^2/(2*s))^2) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hs.le)
      (by positivity)

lemma tail_bound (hs : 0 < s) (hv : 0 < v) :
    K.value s - K.clock s v ≤ 4*s / (3*v^3) := by
  let y := fun z => K.clock s z + 4*s / (3*z^3)
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt y
      (1 / (s * (1+z^2/(2*s))^(n+2)) - 4*s/z^4) z := by
    have hp : (3:ℝ)*z^3 ≠ 0 := by positivity
    have h := (K.clock_deriv hs z).add ((hasDerivAt_const z (4*s)).div
      (((hasDerivAt_id' z).pow 3).const_mul 3) hp)
    convert! h using 1
    norm_num
    field_simp
    ring
  have hm : AntitoneOn y (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      (fun z hz => (hd _ hz).continuousAt.continuousWithinAt)
    · exact fun z hz => (hd _ (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    have hp : 0 < z := interior_subset hz
    rw [(hd z hp).deriv]
    exact sub_nonpos.mpr (deriv_bound n hs hp)
  have hu : Tendsto (fun z : ℝ => 3*z^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).const_mul_atTop (by norm_num)
  have hl : Tendsto y atTop (𝓝 (K.value s)) := by
    have h := (K.clock_limit hs).add
      ((tendsto_const_nhds (x := 4*s)).div_atTop hu)
    rw [add_zero] at h
    exact h
  have ht : K.value s ≤ y v := le_of_tendsto hl
    ((eventually_ge_atTop v).mono (fun _ h => hm hv (hv.trans_le h) h))
  exact sub_le_iff_le_add'.mpr ht

end Kernel

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d : ι → ℝ}
variable {lam Tmax : ℝ} (A : Family L p s lam Tmax d)
include A

lemma tail_zero (K : Kernel n) :
    Tendsto (fun i => (K.value s - K.clock s ((p i).u (p i).T)) / (p i).ε^3)
      L (𝓝 0) := by
  have hs := A.strength
  have hl := A.grav
  have hp : 0 < s / (3 * lam * √(2/s) * (5 * π / 32)) := by positivity
  have hv := ((tendsto_const_nhds (x := 4*s/3)).div A.scaled_speed hp.ne').div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp A.speed_top)
  refine tendsto_const_nhds.squeeze' hv ?_ ?_
  · filter_upwards [A.bounds] with i B
    exact div_nonneg (sub_nonneg.mpr (K.clock_le hs _)) (pow_nonneg B.small.le _)
  filter_upwards [A.bounds,A.speed_top.eventually (eventually_gt_atTop (0:ℝ))] with i B hu
  refine (div_le_div_of_nonneg_right (K.tail_bound hs hu) (pow_nonneg B.small.le 3)).trans ?_
  simp only [Function.comp_apply,Pi.div_apply]
  exact le_of_eq (by ring)

end Family
end ThreeBody.Release.Power
