module

public import ThreeBody.ProbeEvents

/-! # A probability enclosure and the exact precision needed for decoding

The grid criterion asks for dyadic endpoints enclosing the probability
such that *every* number between the endpoints decodes to nine. This is
a statement about this rounding procedure for this experiment.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace ThreeBody.Probes

/-- Normalized Lebesgue outer measure. For a measurable event this is the
probability under the uniform law on the domain. -/
def fraction (A : Set ℝ) := volume.real A / 15015

def envelope := Icc (18*inner/15015) (18*outer/15015)
def recover (p : ℝ) := round (p*15015/(2*σ))

theorem Reliable.enclosure {A : Set ℝ} {b : ℝ} (H : Reliable b A) :
    fraction A ∈ envelope := by
  have hf : volume domain ≠ ⊤ := measure_Icc_lt_top.ne
  have hl := measureReal_mono H.sandwich.1 (measure_ne_top_of_subset H.support hf)
  have hu := measureReal_mono H.sandwich.2
    (measure_ne_top_of_subset (pockets_inside orders.2.2.1) hf)
  rw [length orders.1 (orders.2.1.trans orders.2.2.1)] at hl
  rw [length (orders.1.trans orders.2.1) orders.2.2.1] at hu
  exact ⟨div_le_div_of_nonneg_right hl (by norm_num),div_le_div_of_nonneg_right hu (by norm_num)⟩

theorem decimal {p : ℝ} (h : p ∈ envelope) :
    35413688179009/10^29 < p ∧ p < 35413688179032/10^29 := by
  exact ⟨lt_of_lt_of_le (by norm_num [inner,σ]) h.1,
    lt_of_le_of_lt h.2 (by norm_num [outer,σ])⟩

theorem dyadic {p : ℝ} (h : p ∈ envelope) :
    p ∈ Ioo (428125220/2^80) (428125221/2^80) := by
  exact ⟨lt_of_lt_of_le (by norm_num [inner,σ]) h.1,
    lt_of_le_of_lt h.2 (by norm_num [outer,σ])⟩

theorem decode80 {q : ℝ} (h : q ∈ Icc (428125220/2^80) (428125221/2^80)) :
    recover q = 9 := by
  rw [recover,round_eq_iff,mem_Ico]
  obtain ⟨ha,hb⟩ := h
  norm_num [σ] at *
  constructor <;> linarith only [ha,hb]

def grid (n : ℕ) (j : ℤ) : ℝ := j/2^n
def decodes (n : ℕ) (p : ℝ) : Prop :=
  ∃ i j : ℤ, p ∈ Icc (grid n i) (grid n j) ∧
    ∀ q ∈ Icc (grid n i) (grid n j), recover q = 9

lemma refines {m n : ℕ} (h : m ≤ n) (i : ℤ) :
    grid n (i * 2^(n-m)) = grid m i := by
  unfold grid
  push_cast
  conv_lhs => rhs; rw [← Nat.sub_add_cancel h,pow_add]
  field_simp

lemma decodes.mono {m n : ℕ} {p : ℝ} (h : m ≤ n) (hm : decodes m p) : decodes n p := by
  obtain ⟨i,j,hp,hr⟩ := hm
  refine ⟨i * 2^(n-m),j * 2^(n-m),?_⟩
  rw [refines h,refines h]
  exact ⟨hp,hr⟩

theorem decode56 {p : ℝ} (h : p ∈ envelope) : decodes 56 p := by
  refine ⟨25,26,⟨le_trans (by norm_num [grid,inner,σ]) h.1,
    le_trans h.2 (by norm_num [grid,outer,σ])⟩,?_⟩
  rintro q ⟨ha,hb⟩
  rw [recover,round_eq_iff,mem_Ico]
  norm_num [grid,σ] at ha hb ⊢
  constructor <;> linarith only [ha,hb]

theorem fails55 {p : ℝ} (h : p ∈ envelope) : ¬decodes 55 p := by
  rintro ⟨i,j,⟨hl,hu⟩,h₁⟩
  have hp : grid 55 i < grid 55 13 := hl.trans_lt (h.2.trans_lt (by norm_num [outer,σ,grid]))
  have hi : (i:ℝ) < 13 := by
    unfold grid at hp
    simpa using (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2^55)).mp hp
  have hi' : i < (13:ℤ) := by exact_mod_cast hi
  have hi'' : (i:ℝ) ≤ 12 := by exact_mod_cast (show i ≤ 12 by omega)
  have hh := h₁ (grid 55 i) (left_mem_Icc.mpr (hl.trans hu))
  rw [recover,round_eq_iff,mem_Ico] at hh
  norm_num [grid,σ] at hh
  linarith only [hh.1,hi'']

theorem precision {p : ℝ} (h : p ∈ envelope) (n : ℕ) : decodes n p ↔ 56 ≤ n :=
  ⟨fun hn => by
    by_contra! hh
    exact fails55 h (decodes.mono (by omega : n ≤ 55) hn),
   fun hn => decodes.mono hn (decode56 h)⟩

end ThreeBody.Probes
