module

public import ThreeBody.Growth
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A finite upper bound on the duration of the positive-rank arc

All quantities in the bound come from one observation at time s > 0. The
bound is conservative. Its purpose is to prove finiteness of first contact.
-/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def horizon (s I D z : ℝ) : ℝ :=
  let k := (1-z)/5
  let a := s + 64*D^3
  let b := a * exp (2*log 20/k)
  let M := b*I/s^2
  33*(b + 8*(10*M)^3)

namespace Motion
variable {P : Path E} {T : ℝ} (H : Motion equal T P) (U : Unaligned P T)
include H U

lemma drop_area {s a b k : ℝ} (hs : 0 < s) (hk : 0 < k) (hk' : k = (1-P.zeta s)/5)
    (hsa : s < a) (ha : 64*P.radial s^3 ≤ a)
    (hb : b = a * exp (2*log 20/k)) (hbT : b < T) : P.zeta b ≤ 1/20 := by
  have ha0 := hs.trans hsa
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 20)
  have hab : a < b := by
    rw [hb]
    exact lt_mul_of_one_lt_right ha0 (one_lt_exp_iff.mpr (by positivity))
  have hsub : Icc a b ⊆ Ioo 0 T := fun _ ht => ⟨ha0.trans_le ht.1,ht.2.trans_lt hbT⟩
  have hss : s ∈ Ioo 0 T := ⟨hs,hsa.trans (hab.trans hbT)⟩
  have hbound (t : ℝ) (ht : t ∈ Icc a b) :
      k * P.I t ≤ 4*t*P.excess t := by
    have hp := H.radial_pos (hsub ht)
    have hsu := H.radial_pos hss
    have h2 : 2*P.radial s ≤ P.radial t := by
      apply cube_order (by positivity) hp.le
      linarith only [H.radial_cube U (hsub ht),ha,ht.1]
    have hz := H.gain_before U hs (hsub ht).2 (hsa.le.trans ht.1)
    rw [← hk'] at hz
    have h3 : k*P.radial t ≤ 2*P.excess t := by
      linarith only [hz,mul_le_mul_of_nonneg_left h2 hk.le]
    linarith only [mul_le_mul_of_nonneg_left h3 (hsub ht).1.le,
      mul_le_mul_of_nonneg_left (H.inertia_upper U (hsub ht)) hk.le]
  let f (t : ℝ) := log (P.zeta t) + k/2 * log t
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt f (-2*P.excess t/P.I t + k/(2*t)) t := by
    have ht0 := (hsub ht).1
    have hz := (H.shape_bounds U (hsub ht)).1
    have hi := H.I_pos (hsub ht)
    convert! ((H.zeta_deriv U (hsub ht)).log hz.ne').add
      ((Real.hasDerivAt_log ht0.ne').const_mul (k/2)) using 1
    field_simp
  have hn (t : ℝ) (ht : t ∈ Icc a b) :
      -2*P.excess t/P.I t + k/(2*t) ≤ 0 := by
    have ht0 := (hsub ht).1
    have hi := H.I_pos (hsub ht)
    field_simp
    linarith only [hbound t ht]
  have hval := integrate_sign hab.le hd hn
  have hla := (H.shape_bounds U (hsub (left_mem_Icc.mpr hab.le))).2.1
  have hza := (H.shape_bounds U (hsub (left_mem_Icc.mpr hab.le))).1
  have hzb := (H.shape_bounds U (hsub (right_mem_Icc.mpr hab.le))).1
  have hlogb : log b = log a + 2*log 20/k := by
    rw [hb, Real.log_mul ha0.ne' (exp_pos _).ne',Real.log_exp]
  have hke : k/2*log b = k/2*log a + log 20 := by
    rw [hlogb]
    field_simp
  apply (Real.log_le_log_iff hzb (by positivity : (0:ℝ) < 1/20)).mp
  rw [Real.log_div one_ne_zero (by norm_num : (20:ℝ) ≠ 0),Real.log_one]
  unfold f at hval
  linarith only [hval,hke,Real.log_nonpos hza.le hla]

lemma close_to_line {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : 33*b ≤ T)
    (hz : P.zeta a ≤ 1/20) (hD : 10*P.radial a ≤ P.radial b) : False := by
  have hb0 := ha.trans hab
  have hbt : b < T := by linarith only [hb0,hb]
  have ht : b ∈ Ioo 0 T := ⟨hb0,hbt⟩
  have h1 := H.gain_after U ha hbt hab.le hz
  have h2 := H.excess_upper U ht
  have hp := H.radial_pos ht
  have he : P.I b/(T-b) ≤ P.radial b/16 := by
    rw [div_le_iff₀ (sub_pos.mpr hbt)]
    have hh : 32*b ≤ T-b := by linarith only [hb]
    linarith only [H.inertia_upper U ht,mul_le_mul_of_nonneg_right hh hp.le]
  linarith only [hp,h1,h2,he,hD]

/-- Equal masses in the units of 'equal'. The only dynamical hypotheses are
the zero-energy Newton equations on the open arc, continuous positions up to
total collision, and absence of an earlier alignment. -/
theorem duration_bound {s : ℝ} (hs : s ∈ Ioo 0 T) (hz : P.zeta s < 1) :
    T < horizon s (P.I s) (P.radial s) (P.zeta s) := by
  let k := (1-P.zeta s)/5
  let a := s + 64*P.radial s^3
  let b := a * exp (2*log 20/k)
  let M := b*P.I s/s^2
  let c := b + 8*(10*M)^3
  have h0 := hs.1
  have h1 := H.radial_pos hs
  have h2 := H.I_pos hs
  have hk : 0 < k := div_pos (sub_pos.mpr hz) (by norm_num)
  have hsa : s < a := lt_add_of_pos_right _ (by positivity)
  have ha := h0.trans hsa
  have hab : a < b := lt_mul_of_one_lt_right ha (one_lt_exp_iff.mpr
    (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hk))
  have hb := ha.trans hab
  have hm : 0 < M := by unfold M; positivity
  have hbc : b < c := lt_add_of_pos_right _ (by positivity)
  have hc := hb.trans hbc
  by_contra! hT
  change 33*c ≤ T at hT
  have hcT : c < T := by linarith
  have hbT := hbc.trans hcT
  have hzl := H.drop_area U h0 hk rfl hsa (le_add_of_nonneg_left h0.le) rfl hbT
  have hd : P.radial b ≤ M := H.radial_growth U h0 hbT (hsa.trans hab).le
  have hC : c ∈ Ioo 0 T := ⟨hc,hcT⟩
  have h3 : 10*M ≤ P.radial c := by
    apply cube_order (by positivity) (H.radial_pos hC).le
    have he : 8*(10*M)^3 ≤ c := le_add_of_nonneg_left hb.le
    linarith only [he,H.radial_cube U hC]
  exact H.close_to_line U hb hbc hT hzl (by linarith only [hd,h3])

end Motion

theorem no_eternal_ejection {P : Path E}
    (H : ∀ T : ℝ, 0 < T → Motion equal T P ∧ Unaligned P T)
    {s : ℝ} (hs : 0 < s) (hz : P.zeta s < 1) : False := by
  let b := horizon s (P.I s) (P.radial s) (P.zeta s)
  let T := max s b + 1
  have hst : s < T := (le_max_left s b).trans_lt (lt_add_one _)
  obtain ⟨h,u⟩ := H T (hs.trans hst)
  have hb : b < T := (le_max_right s b).trans_lt (lt_add_one _)
  exact hb.not_ge (h.duration_bound u ⟨hs,hst⟩ hz).le

end ThreeBody
