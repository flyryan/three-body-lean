module

public import ThreeBody.ShortBranch

/-! # A simultaneous change of scale and physical time

Along a trip of duration T take q(t) = 1 + h(1-t/T). The trial curve
has positions q² X and clock derivative q³. It starts at collision and
ends at exactly the same triangle. The three primitives below keep the
action calculation on the original time interval.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Dilation

def rate (T h : ℝ) := -h/T
def q (T h t : ℝ) := 1+h+rate T h*t

/-- Integral of q³. -/
def clock (T h t : ℝ) :=
  (1+h)^3*t + 3*(1+h)^2*rate T h*(t^2/2) +
  (1+h)*(rate T h)^2*t^3 + (rate T h)^3*(t^4/4)

/-- Integral of q. -/
def base (T h t : ℝ) := (1+h)*t + rate T h*(t^2/2)

/-- Upper bound for the inertia on the original trip. Here j = I(T)/T. -/
def cap (T j e t : ℝ) := j*t + e*t*(t-T)

/-- Integral of the inertia bound. -/
def area (T j e t : ℝ) := (j-e*T)*(t^2/2) + e*(t^3/3)

def step (T h : ℝ) := T*(3/2+h+h^2/4)
def changed (T h : ℝ) := T + h*step T h

variable {T h t c : ℝ}

lemma dq (T h t : ℝ) : HasDerivAt (q T h) (rate T h) t := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' t).const_mul (rate T h)).const_add (1+h))

lemma dclock (T h t : ℝ) : HasDerivAt (clock T h) (q T h t ^ 3) t := by
  have a := hasDerivAt_id' t
  convert! ((((a.const_mul ((1+h)^3)).add (((a.pow 2).div_const 2).const_mul
      (3*(1+h)^2*rate T h))).add ((a.pow 3).const_mul ((1+h)*rate T h^2))).add
      (((a.pow 4).div_const 4).const_mul (rate T h^3))) using 1
  unfold q
  ring

lemma dbase (T h t : ℝ) : HasDerivAt (base T h) (q T h t) t := by
  have a := hasDerivAt_id' t
  convert! (a.const_mul (1+h)).add (((a.pow 2).div_const 2).const_mul (rate T h)) using 1
  unfold q
  ring

lemma darea (T j e t : ℝ) : HasDerivAt (area T j e) (cap T j e t) t := by
  have a := hasDerivAt_id' t
  convert! (((a.pow 2).div_const 2).const_mul (j-e*T)).add
    (((a.pow 3).div_const 3).const_mul e) using 1
  unfold cap
  ring

lemma q_cont (T h : ℝ) : Continuous (q T h) := continuous_iff_continuousAt.mpr
  (fun t => (dq T h t).continuousAt)
lemma clock_cont (T h : ℝ) : Continuous (clock T h) :=
  continuous_iff_continuousAt.mpr (fun t => (dclock T h t).continuousAt)

@[simp] lemma clock_zero (T h : ℝ) : clock T h 0 = 0 := by simp [clock]
@[simp] lemma base_zero (T h : ℝ) : base T h 0 = 0 := by simp [base]
@[simp] lemma area_zero (T j e : ℝ) : area T j e 0 = 0 := by simp [area]
lemma q_end (ht : 0 < T) (h : ℝ) : q T h T = 1 := by
  unfold q rate
  rw [div_mul_cancel₀ _ ht.ne']
  ring
lemma clock_end (ht : 0 < T) (h : ℝ) : clock T h T = changed T h := by
  unfold clock rate changed step
  field_simp
  ring
lemma base_end (ht : 0 < T) (h : ℝ) : base T h T = T*(1+h/2) := by
  unfold base rate
  field_simp
  ring

/-- c can be as close to 1 as desired when h is small. -/
structure Valid (T h c : ℝ) : Prop where
  time : 0 < T
  floor : 0 < c
  at_start : c ≤ 1+h
  at_end : c ≤ 1

namespace Valid
variable (H : Valid T h c)
include H

lemma scale (ht : t ∈ Icc 0 T) : c ≤ q T h t := by
  have hh := H.time
  apply le_of_mul_le_mul_right _ hh
  unfold q rate
  field_simp
  linarith only [mul_le_mul_of_nonneg_right H.at_start (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_right H.at_end ht.1]

lemma strict : StrictMonoOn (clock T h) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (clock_cont _ _).continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(dclock T h t).deriv]
  exact pow_pos (H.floor.trans_le (H.scale (Ioo_subset_Icc_self ht))) _

lemma lower (ht : t ∈ Ioc 0 T) : c^3*t ≤ clock T h t := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (clock T h) (fun s => q T h s^3)
    ht.1 (clock_cont T h).continuousOn (fun s _ => dclock T h s)
  rw [clock_zero,sub_zero,sub_zero] at he
  apply (le_div_iff₀ ht.1).mp
  rw [← he]
  exact pow_le_pow_left₀ H.floor.le (H.scale ⟨hs.1.le,hs.2.le.trans ht.2⟩) 3

lemma maps (ht : t ∈ Ioc 0 T) : clock T h t ∈ Ioc 0 (changed T h) := by
  rw [← clock_end H.time]
  exact ⟨(mul_pos (pow_pos H.floor 3) ht.1).trans_le (H.lower ht),
    H.strict.monotoneOn (Ioc_subset_Icc_self ht) (right_mem_Icc.mpr H.time.le) ht.2⟩

lemma positive : 0 < changed T h :=
  (H.maps (right_mem_Ioc.mpr H.time)).1.trans_le (H.maps (right_mem_Ioc.mpr H.time)).2

lemma interior (ht : t ∈ Ioo 0 T) : clock T h t ∈ Ioo 0 (changed T h) := by
  refine ⟨(H.maps (Ioo_subset_Ioc_self ht)).1,?_⟩
  rw [← clock_end H.time]
  exact H.strict (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr H.time.le) ht.2

end Valid
end ThreeBody.Dilation
