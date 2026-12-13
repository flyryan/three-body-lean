module

public import ThreeBody.RadialSeriesInput

/-! # Strict comparison by finite sums with successively better data -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma partial_param (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : y ≤ z) (n : ℕ) :
    partialTime n x y ≤ partialTime n x z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partial_add,partial_add]
    gcongr

lemma partial_cont (n : ℕ) (x : ℝ) : Continuous (fun y => partialTime n x y) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [partial_add]
    fun_prop

/-- A simultaneously refined ratio and number of terms detects
precisely the strict lower cut of the limiting time. -/
theorem lower_cut (hx : 0 ≤ x) (hy : y ∈ Ico (0:ℝ) 1)
    {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Icc 0 y) (hl : Tendsto b atTop (𝓝 y)) :
    t < value x y ↔ ∃ n, t < partialTime n x (b n) := by
  constructor
  · intro ht
    obtain ⟨n,hn⟩ := ((lower_limit hx hy).eventually (Ioi_mem_nhds ht)).exists
    have hh := ((partial_cont n x).continuousAt.tendsto.comp hl)
    obtain ⟨m,hm,hm'⟩ := ((hh.eventually (Ioi_mem_nhds hn)).and
      (eventually_ge_atTop n)).exists
    exact ⟨m,lt_of_lt_of_le hm (partial_mono hx (hb m).1 hm')⟩
  rintro ⟨n,hn⟩
  exact hn.trans_le ((partial_param hx (hb n).1 (hb n).2 n).trans
    (enclosure hx (Ico_subset_Icc_self hy) n).1)

end ThreeBody.Sundman.RadialSeries
