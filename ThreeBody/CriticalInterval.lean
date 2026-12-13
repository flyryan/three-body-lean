module

public import ThreeBody.ThreeReadings
public import ThreeBody.LaunchCount

/-! # Energy bracket from the two one-sided shot spacings

All decimal endpoints here are rational. This theorem uses the rate and
curvature bounds on the whole rectangle and the three shot inequalities.
No enclosure of the location of the peak is an input.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe

def lower : ℝ :=
  5126394983418244385962783945791578320491531457584599612966368995374155953 / 10^74

def upper : ℝ :=
  5126394983418244385962783945791578320491531457584599612966368995374155985 / 10^74

theorem endpoints :
    (5:ℝ)/100 < lower ∧ lower < probe ∧ probe < upper ∧ upper < (6:ℝ)/100 ∧
    upper - lower = 32 / 10^74 := by norm_num [lower,probe,upper]

theorem narrower :
    90 * (upper - lower) < 29 / 10^72 := by norm_num [upper,lower]

theorem inside {r z : ℝ} (hr : r ∈ Icc (71/100) (72/100)) (hz : z ∈ Icc lower upper) :
    z*r ∈ band := by
  obtain ⟨u,_,_,v,_⟩ := endpoints
  have zl : 0 ≤ z := le_trans (by norm_num : (0:ℝ) ≤ 5/100) (u.le.trans hz.1)
  have zp : z ≤ 6/100 := hz.2.trans v.le
  constructor
  · exact mul_nonneg zl (le_trans (by norm_num) hr.1)
  unfold cap
  exact (mul_le_mul_of_nonneg_left hr.2 zl).trans (by linarith only [zp])

variable {S : ℝ → ℝ → ℝ} {floor r y : ℝ}

/-- These signs use rational margins, rather than a test for equality
between a rounded decimal and a possibly irrational critical energy. -/
theorem signs (H : Bounds S floor) (hr : r ∈ Icc (71/100) (72/100))
    (P : Shots S (probe*r) y) :
    y < H.top (lower*r) ∧ H.top (upper*r) < y := by
  obtain ⟨_,a,b,_,_⟩ := endpoints
  have h := inside hr (show probe ∈ Icc lower upper from ⟨a.le,b.le⟩)
  have m := inside hr (left_mem_Icc.mpr (a.trans b).le)
  have n := inside hr (right_mem_Icc.mpr (a.trans b).le)
  have r0 : 0 ≤ r := le_trans (by norm_num) hr.1
  obtain ⟨lo,hi⟩ := P.residual H h
  have dl := (H.drop m h (mul_le_mul_of_nonneg_right a.le r0)).1
  have du := (H.drop h n (mul_le_mul_of_nonneg_right b.le r0)).1
  have x := mul_le_mul_of_nonneg_left hr.1 (sub_nonneg.mpr a.le)
  have z := mul_le_mul_of_nonneg_left hr.1 (sub_nonneg.mpr b.le)
  have A : (1:ℝ) / 10^82 < 36/10000 * ((probe-lower) * (71/100)) := by
    norm_num [probe,lower]
  have B : (8:ℝ) / 10^76 < 36/10000 * ((upper-probe) * (71/100)) := by
    norm_num [probe,upper]
  constructor
  · linarith only [A,lo,dl,x]
  linarith only [B,hi,du,z]

theorem encloses (H : Bounds S floor) (hr : r ∈ Icc (71/100) (72/100))
    (P : Shots S (probe*r) y) :
    ∃! c, c ∈ Ioo lower upper ∧ H.top (c*r) = y := by
  obtain ⟨a,b⟩ := signs H hr P
  have le := (endpoints.2.1.trans endpoints.2.2.1).le
  have pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have continuous : ContinuousOn (fun c => H.top (c*r)) (Icc lower upper) :=
    H.cont.comp (continuousOn_id.mul continuousOn_const) (fun _ ht => inside hr ht)
  obtain ⟨c,hc,ht⟩ := intermediate_value_Ioo' le continuous
    (show y ∈ Ioo _ _ from ⟨b,a⟩)
  refine ⟨c,⟨hc,ht⟩,?_⟩
  rintro m ⟨hm,hm'⟩
  exact mul_right_cancel₀ pos.ne' (H.decreases.injOn
    (inside hr (Ioo_subset_Icc_self hm)) (inside hr (Ioo_subset_Icc_self hc)) (hm'.trans ht.symm))

/-- The count includes the unique direct launch from Newton's equations.
Completeness and nonduplication of the *other* launches are hypotheses. -/
theorem bracketed_count {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {M : Masses} {Q : Bodies E} {b : E} {lift : ℝ → ℝ → Bodies E}
    (hq : triangle Q) (H : Bounds S floor) (hf : floor ≤ y)
    (C : Correspondence M Q b S y r lift)
    (hr : r ∈ Icc (71/100) (72/100)) (P : Shots S (probe*r) y) :
    ∃! c, c ∈ Ioo lower upper ∧ ∀ e, 0 ≤ e →
      (launches M Q b e).Finite ∧ (launches M Q b e).ncard = total e c := by
  obtain ⟨c,⟨hc,ht⟩,_⟩ := encloses H hr P
  have pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have main := fun (e : ℝ) (he : 0 ≤ e) =>
    C.at_transition hq H hf pos (inside hr (Ioo_subset_Icc_self hc)) ht he
  refine ⟨c,⟨hc,main⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  have p : 0 ≤ z := (by norm_num : 0 ≤ (5:ℝ)/100).trans (endpoints.1.trans hz.1).le
  exact total_two.mp ((main z p).2.symm.trans ((hz' z p).2.trans (total_two.mpr rfl)))

end ThreeBody.Lobe
