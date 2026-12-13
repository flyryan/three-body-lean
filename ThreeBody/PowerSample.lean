module

public import ThreeBody.PowerClock
public import ThreeBody.PowerTerminal

/-! # Mean-value points on intervals of different lengths -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d x : ι → ℝ} {s lam Tmax : ℝ}

lemma select_points {R : ι → ℝ → Prop}
    (h : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, R i t) :
    ∃ x : ι → ℝ, (∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) ∧ ∀ᶠ i in L, R i (x i) := by
  classical
  let x (i : ι) := if hi : ∃ t ∈ Ioo 0 (p i).T, R i t then hi.choose else 0
  have hh : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T ∧ R i (x i) := by
    filter_upwards [h] with i hi
    unfold x
    rw [dite_eq_left hi]
    exact hi.choose_spec
  exact ⟨x,hh.mono (fun _ h => h.1),hh.mono (fun _ h => h.2)⟩

namespace Family
variable (A : Family L p s lam Tmax d)
include A

lemma restrict {l : Filter ι} (hl : l ≤ L) : Family l p s lam Tmax d :=
  ⟨A.strength,A.grav,A.thin.mono_left hl,A.tol.mono_left hl,A.bounds.filter_mono hl⟩

/-- The sampled gap can vary arbitrarily. It suffices to treat finer
filters along which it converges, including to zero. -/
lemma by_gap {z : ι → ℝ} {v : ℝ}
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (h : ∀ l : Filter ι, l ≤ L → ∀ c ∈ Icc (0:ℝ) 1,
      Tendsto (fun i => (p i).a (x i)) l (𝓝 c) → Tendsto z l (𝓝 v)) :
    Tendsto z L (𝓝 v) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  let a := fun i => (p i).a (x i)
  have hm : Icc (0:ℝ) 1 ∈ Ultrafilter.map a U := by
    rw [Ultrafilter.mem_map,← Ultrafilter.mem_coe]
    apply hu
    show ∀ᶠ i in L, a i ∈ Icc (0:ℝ) 1
    filter_upwards [A.bounds,hx] with i B ht
    have hi := Ioo_subset_Icc_self ht
    exact ⟨(B.gap _ hi).le,B.short hi⟩
  obtain ⟨c,hc,he⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at he
  exact h _ hu c hc he

lemma force_limit (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => (p i).f (x i)) L (𝓝 s) := by
  refine A.lower_field.squeeze' A.upper_field ?_ ?_
  · filter_upwards [A.bounds,hx] with i B h
    exact (B.force h).1
  filter_upwards [A.bounds,hx] with i B h
  exact (B.force h).2

lemma Q_limit (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => Q (p i) s (x i)) L (𝓝 1) := by
  have hl := (A.tol.div_const s).const_sub 1
  have hu := (A.tol.div_const s).const_add 1
  rw [zero_div,sub_zero] at hl
  rw [zero_div,add_zero] at hu
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [A.bounds,hx] with i B h
    exact (B.Q_bounds (Ioo_subset_Icc_self h)).1
  filter_upwards [A.bounds,hx] with i B h
  exact (B.Q_bounds (Ioo_subset_Icc_self h)).2

lemma rate_limit (n : ℕ) {c : ℝ} (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (ha : Tendsto (fun i => (p i).a (x i)) L (𝓝 c)) :
    Tendsto (fun i => rate (p i) s n (x i)) L (𝓝 (c ^ n)) := by
  have hv := ((A.Q_limit hx).pow (n+2)).const_mul s
  rw [one_pow,mul_one] at hv
  have hh := ((A.force_limit hx).mul (ha.pow n)).div hv A.strength.ne'
  rw [mul_div_cancel_left₀ _ A.strength.ne'] at hh
  exact hh

lemma rate_zero (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => rate (p i) s 0 (x i)) L (𝓝 1) := by
  have hv := ((A.Q_limit hx).pow 2).const_mul s
  rw [one_pow,mul_one] at hv
  have hh := (A.force_limit hx).div hv A.strength.ne'
  rw [div_self A.strength.ne'] at hh
  simp only [rate,pow_zero,mul_one,zero_add]
  exact hh

end Family
end ThreeBody.Release.Power
