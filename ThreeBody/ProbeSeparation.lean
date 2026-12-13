module

public import ThreeBody.ClockPhase

/-! # All observation intervals, including displacements from their centers -/
@[expose] public section
noncomputable section
namespace ThreeBody.Probes

def turns : ℕ := 15015 * ((2^192)^3 / (33 * 15015))
def σ : ℝ := 1 / 15015^3
def inner : ℝ := σ - σ^2
def outer : ℝ := σ + σ^2
def gap : ℝ := 1 / (2*15015)

theorem size : 0 < turns ∧ 15015 ∣ turns ∧ (15015:ℝ)/turns < σ := by
  have h : 15015*15015^3 < turns := by decide
  have hn : 0 < turns := Nat.zero_lt_of_lt h
  refine ⟨hn,dvd_mul_right _ _,?_⟩
  unfold σ
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

lemma orders : 0 < inner ∧ inner < outer ∧ outer < 1/2 ∧ σ < outer ∧ 5*outer < gap := by
  norm_num [inner,outer,σ,gap]

theorem schedule_bounds {z : ℕ × ℕ} (hz : z ∈ forbidden) :
    0 < z.1 ∧ z.1 ≤ 15015 ∧ z.2 < z.1 ∧ z.1 ∣ turns := by
  obtain ⟨h₁,h₂,h₃⟩ := schedule.2 z hz
  exact ⟨Nat.zero_lt_of_lt h₂,Nat.le_of_dvd (by decide) h₃,h₂,h₃.trans size.2.1⟩

theorem motion {z : ℕ × ℕ} (hz : z ∈ forbidden) {s t w : ℝ} (hs : |s-t| ≤ w) :
    |phase turns z.1 z.2 s - phase turns z.1 z.2 t| ≤ 2*w := by
  obtain ⟨hp,_,hr,hd⟩ := schedule_bounds hz
  have hn := size.1
  have hl : (z.2:ℝ) ≤ turns := by exact_mod_cast hr.le.trans (Nat.le_of_dvd hn hd)
  have hx : 0 ≤ ratio turns z.1 z.2 := by
    unfold ratio
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hl) (by positivity))
  have hu : ratio turns z.1 z.2 ≤ 2 := by
    have ha : (turns:ℝ)-z.2 ≤ z.1*(turns:ℝ) := by
      refine (sub_le_self _ (by positivity)).trans ?_
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp)
    unfold ratio
    linarith only [(div_le_one (by positivity : 0 < (z.1:ℝ)*turns)).mpr ha]
  unfold phase
  rw [← sub_mul,add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg hx,mul_comm]
  exact mul_le_mul hu hs (abs_nonneg _) (by norm_num)

theorem hit {k : ℕ} (hk : k < 15015) (h : k ∉ centers) :
    ∃ z ∈ forbidden, ∃ j : ℤ, ∀ s : ℝ, |s-k| ≤ outer →
      |phase turns z.1 z.2 s - j| < 3*outer := by
  have ha : ¬avoids forbidden k := fun hh => h ((survives _ hk).mp hh)
  unfold avoids at ha
  push Not at ha
  obtain ⟨z,hz,he⟩ := ha
  obtain ⟨_,_,hr,hd⟩ := schedule_bounds hz
  obtain ⟨j,hj⟩ := near size.1 hr hd hk he
  refine ⟨z,hz,j,fun s hs => ?_⟩
  apply lt_of_le_of_lt (abs_sub_le _ (phase turns z.1 z.2 k) _)
  linarith only [motion hz hs,hj,size.2.2,orders.2.2.2.1]

theorem miss {k : ℕ} (h : k ∈ centers) {z : ℕ × ℕ} (hz : z ∈ forbidden)
    (j : ℤ) {s : ℝ} (hs : |s-k| ≤ outer) :
    gap - 2*outer < |phase turns z.1 z.2 s - j| := by
  obtain ⟨hp,hp',hr,hd⟩ := schedule_bounds hz
  have hk := nine.2 k h
  have hh := far size.1 hr hd hk ((survives k hk).mpr h z hz) j
  have hl : 1/(15015:ℝ) ≤ 1/z.1 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp')
  have ha := abs_sub_le (phase turns z.1 z.2 k) (phase turns z.1 z.2 s) (j:ℝ)
  rw [abs_sub_comm (phase _ _ _ k) (phase turns z.1 z.2 s)] at ha
  have hb : (1:ℝ)/15015 = 2*gap := by norm_num [gap]
  linarith only [ha,hb,hl,hh,motion hz hs,size.2.2,orders.2.2.2.1,orders.2.2.2.2,
    orders.1,orders.2.1]

/-- A single separation test works at every point of each whole interval.
No orbit or physical bound is an assumption of this arithmetic result. -/
theorem classify {k : ℕ} (hk : k < 15015) {s : ℝ} (hs : |s-k| ≤ outer) :
    (∀ z ∈ forbidden, ∀ j : ℤ, gap - 2*outer < |phase turns z.1 z.2 s - j|) ↔
    k ∈ centers := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨z,hz,j,hj⟩ := hit hk hn
    linarith only [h z hz j,hj s hs,orders.2.2.2.2]
  exact fun h _ hz j => miss h hz j hs

end ThreeBody.Probes
