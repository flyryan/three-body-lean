module

public import ThreeBody.TrialValue

/-! # What an intervening action minimum would imply

A two-sided minimum forces the target energy. At a boundary minimum we
only need agreement of the energy there. In both cases the quadratic
coefficient of the finite comparison has to be nonnegative.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Dilation

variable {T j e b c u v : ℝ}

lemma step_at (T : ℝ) : step T 0 = T*(3/2) := by simp [step]
lemma step_cont (T : ℝ) : Continuous (step T) := by unfold step; fun_prop
lemma changed_cont (T : ℝ) : Continuous (changed T) :=
  continuous_const.add (continuous_id.mul (step_cont T))

lemma valid_near (ht : 0 < T) (hc : c ∈ Ioo 0 1) :
    ∀ᶠ h in 𝓝 (0:ℝ), Valid T h c ∧ 0 < step T h := by
  have hl : 0 < step T 0 := by rw [step_at]; positivity
  filter_upwards [lt_mem_nhds (sub_neg.mpr hc.2),(step_cont T).continuousAt.eventually
    (lt_mem_nhds hl)] with h hh hp
  exact ⟨⟨ht,hc.1,by linarith only [hh],hc.2.le⟩,hp⟩

lemma right_moves (ht : 0 < T) (hc : c ∈ Ioo 0 1) (hl : u ≤ T) (hr : T < v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Valid T h c ∧ changed T h ∈ Icc u v := by
  have hh : changed T 0 < v := by simpa [changed] using hr
  filter_upwards [(valid_near ht hc).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,((changed_cont T).continuousWithinAt (x:=0)).eventually
      (gt_mem_nhds hh)] with h H hp h'
  exact ⟨H.1,hl.trans (le_add_of_nonneg_right (mul_nonneg (le_of_lt hp) H.2.le)),h'.le⟩

lemma left_moves (ht : 0 < T) (hc : c ∈ Ioo 0 1) (hl : u < T) (hr : T ≤ v) :
    ∀ᶠ h in 𝓝[<] (0:ℝ), Valid T h c ∧ changed T h ∈ Icc u v := by
  have hh : u < changed T 0 := by simpa [changed] using hl
  filter_upwards [(valid_near ht hc).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,((changed_cont T).continuousWithinAt (x:=0)).eventually
      (lt_mem_nhds hh)] with h H hp h'
  exact ⟨H.1,h'.le,(add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (le_of_lt hp) H.2.le)).trans hr⟩

/-- For h of either sign, a minimum makes the right-hand side nonnegative. -/
def Test (u v T j e b c : ℝ) :=
  ∀ h : ℝ, Valid T h c → changed T h ∈ Icc u v →
    0 ≤ (b-e)*h*step T h + h^2*coefficient T j e c h

theorem Test.interior (ht : 0 < T) (hc : c ∈ Ioo 0 1) (hl : u < T) (hr : T < v)
    (h : Test u v T j e b c) : e = b := by
  let g := fun h => (b-e)*step T h + h*coefficient T j e c h
  have hg : Continuous g := by unfold g step coefficient; fun_prop
  have hh (x : ℝ) (h₁ : Valid T x c) (h₂ : changed T x ∈ Icc u v) : 0 ≤ x*g x := by
    unfold g
    linarith only [h x h₁ h₂]
  have hp : 0 ≤ g 0 := by
    apply ge_of_tendsto ((hg.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto)
    filter_upwards [right_moves ht hc hl.le hr, self_mem_nhdsWithin] with x hx hx'
    exact nonneg_of_mul_nonneg_right (hh x hx.1 hx.2) hx'
  have hn : g 0 ≤ 0 := by
    apply le_of_tendsto ((hg.continuousWithinAt (s := Iio 0) (x := 0)).tendsto)
    filter_upwards [left_moves ht hc hl hr.le, self_mem_nhdsWithin] with x hx hx'
    by_contra! hu
    exact (hh x hx.1 hx.2).not_gt (mul_neg_of_neg_of_pos hx' hu)
  have hz := hn.antisymm hp
  simp only [g,zero_mul,add_zero,step_at] at hz
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))).symm

theorem Test.quadratic (ht : 0 < T) (hc : c ∈ Ioo 0 1)
    (hl : u ≤ T) (hr : T ≤ v) (hu : u < v) (h : Test u v T j e e c) :
    0 ≤ coefficient T j e c 0 := by
  have hg : Continuous (coefficient T j e c) := by unfold coefficient; fun_prop
  have hh (x : ℝ) (hx : x ≠ 0) (h₁ : Valid T x c) (h₂ : changed T x ∈ Icc u v) :
      0 ≤ coefficient T j e c x := by
    have h' := h x h₁ h₂
    rw [sub_self,zero_mul,zero_mul,zero_add] at h'
    exact nonneg_of_mul_nonneg_right h' (sq_pos_of_ne_zero hx)
  rcases hr.eq_or_lt with h₁|h₁
  · apply ge_of_tendsto ((hg.continuousWithinAt (s := Iio 0) (x := 0)).tendsto)
    filter_upwards [left_moves ht hc (hu.trans_eq h₁.symm) hr,self_mem_nhdsWithin] with x hx hx'
    exact hh x (ne_of_lt hx') hx.1 hx.2
  apply ge_of_tendsto ((hg.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto)
  filter_upwards [right_moves ht hc hl h₁,self_mem_nhdsWithin] with x hx hx'
  exact hh x (ne_of_gt hx') hx.1 hx.2

theorem obstruction (ht : 0 < T) (hl : u ≤ T) (hr : T ≤ v) (hu : u < v)
    (ha : u = T → e = b) (hb : T = v → e = b)
    (h : ∀ c ∈ Ioo (0:ℝ) 1, Test u v T j e b c) :
    0 ≤ 3*j+2*b*T := by
  have he : e = b := by
    rcases hl.eq_or_lt with hl|hl
    · exact ha hl
    rcases hr.eq_or_lt with hr|hr
    · exact hb hr
    have hc : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    exact Test.interior ht hc hl hr (h _ hc)
  subst e
  have hg : ContinuousAt (fun c => coefficient T j b c 0) 1 := by
    unfold coefficient
    fun_prop (disch := norm_num)
  have hh : 0 ≤ coefficient T j b 1 0 := by
    apply ge_of_tendsto (hg.continuousWithinAt (s := Iio 1)).tendsto
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with c hc
    exact Test.quadratic ht hc hl hr hu (h _ hc)
  unfold coefficient at hh
  linarith only [hh]

end ThreeBody.Dilation
