module

public import ThreeBody.ObliqueWindow

/-! # An angle-independent exclusion argument for all releases -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma positive (hd : 0 < δ) :
    ∀ᶠ i in L, δ ≤ (p i).C 0 / (p i).ε + 7*M/16 →
      0 < (p i).a (p i).T ∧ (p i).C (p i).T = 1 := by
  apply eventually_iff.mpr
  apply mem_iff_ultrafilter.mpr
  intro U hu
  change ∀ᶠ i in (U : Filter ι), δ ≤ (p i).C 0 / (p i).ε + 7*M/16 →
    0 < (p i).a (p i).T ∧ (p i).C (p i).T = 1
  by_cases hf : ∀ᶠ i in (U : Filter ι), (p i).C 0 / (p i).ε + 7*M/16 < δ
  · exact hf.mono fun _ h hh => (h.not_ge hh).elim
  by_cases he : ∀ᶠ i in (U : Filter ι), width lam M K / lam ≤ (p i).C 0 / (p i).ε
  · filter_upwards [A.exterior.filter_mono hu,he] with i N h
    exact fun _ => N.1 h
  have hp := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hf)
  have ho := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)
  obtain ⟨w,hw,hv⟩ := cluster U (lo := δ-7*M/16) (hi := width lam M K / lam)
    (x := fun i => (p i).C 0 / (p i).ε) (by
      filter_upwards [hp,ho] with i h₁ h₂
      exact ⟨sub_le_iff_le_add.mpr (le_of_not_gt h₁),(lt_of_not_ge h₂).le⟩)
  have hs := (A.layer hu hv).positive_side (hd.trans_le (sub_le_iff_le_add.mp hw.1))
  exact hs.mono fun _ h _ => h

lemma negative (hd : 0 < δ) :
    ∀ᶠ i in L, (p i).C 0 / (p i).ε + 7*M/16 ≤ -δ →
      0 < (p i).a (p i).T ∧ (p i).C (p i).T = -1 := by
  apply eventually_iff.mpr
  apply mem_iff_ultrafilter.mpr
  intro U hu
  change ∀ᶠ i in (U : Filter ι), (p i).C 0 / (p i).ε + 7*M/16 ≤ -δ →
    0 < (p i).a (p i).T ∧ (p i).C (p i).T = -1
  by_cases hf : ∀ᶠ i in (U : Filter ι), -δ < (p i).C 0 / (p i).ε + 7*M/16
  · exact hf.mono fun _ h hh => (h.not_ge hh).elim
  by_cases he : ∀ᶠ i in (U : Filter ι), (p i).C 0 / (p i).ε ≤ -(width lam M K / lam)
  · filter_upwards [A.exterior.filter_mono hu,he] with i N h
    exact fun _ => N.2 h
  have hp := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hf)
  have ho := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)
  obtain ⟨w,hw,hv⟩ := cluster U (lo := -(width lam M K / lam)) (hi := -δ-7*M/16)
    (x := fun i => (p i).C 0 / (p i).ε) (by
      filter_upwards [hp,ho] with i h₁ h₂
      exact ⟨(lt_of_not_ge h₂).le, le_sub_iff_add_le.mpr (le_of_not_gt h₁)⟩)
  have hs := (A.layer hu hv).negative_side
    ((le_sub_iff_add_le.mp hw.2).trans_lt (neg_lt_zero.mpr hd))
  exact hs.mono fun _ h _ => h

theorem sides (hd : 0 < δ) :
    ∀ᶠ i in L,
      (δ ≤ (p i).C 0 / (p i).ε + 7*M/16 →
        0 < (p i).a (p i).T ∧ (p i).C (p i).T = 1) ∧
      ((p i).C 0 / (p i).ε + 7*M/16 ≤ -δ →
        0 < (p i).a (p i).T ∧ (p i).C (p i).T = -1) :=
  (A.positive hd).and (A.negative hd)

/-- For a family of actual terminal binaries the limiting slope is forced.
No limiting angle, rate of approach, or prior boundedness is assumed. -/
theorem binary_limit (h : ∀ᶠ i in L, (p i).a (p i).T = 0) :
    Tendsto (fun i => (p i).C 0 / (p i).ε) L (𝓝 (-7*M/16)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [A.sides hd,h] with i hs hz
  rw [Real.dist_eq,neg_mul,neg_div,sub_neg_eq_add,abs_lt]
  exact ⟨lt_of_not_ge fun hn => (hs.2 hn).1.ne' hz,lt_of_not_ge fun hp => (hs.1 hp).1.ne' hz⟩

end Window

end ThreeBody.Release.Oblique
