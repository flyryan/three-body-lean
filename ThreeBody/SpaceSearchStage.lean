module

public import ThreeBody.SpaceSearchConverge

/-! # Expanding the rational windows and doubling the series order -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {u : ℝ} {l r : ℚ}

/-- The first half-width is 1/4. Each additional window halves the
distance from its two endpoints to the edge of the convergence disk. -/
def window (m : ℕ) : ℚ := 1 - (3/4:ℚ)*noise m

def stageOrder (j : ℕ) : ℕ := 8*2^j

def attempt (o : Oracle) (ε : ℚ) (n m : ℕ) : Box :=
  let b := budgetBox (-(window m)) (window m) n
  if crosses o b then scan o ε (bits n) b else b

/-- At most m+1 windows are tested. A result still needs 'check'. -/
def windows (o : Oracle) (ε : ℚ) (n : ℕ) : ℕ → Box
  | 0 => attempt o ε n 0
  | m+1 =>
    let b := windows o ε n m
    if check o ε b then b else attempt o ε n (m+1)

def stage (o : Oracle) (ε : ℚ) (j : ℕ) : Box :=
  windows o ε (stageOrder j) j

lemma stageOrder_limit : Tendsto stageOrder atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro j
  simpa only [id,stageOrder] using
    (show j ≤ 8 * 2^j by have h := Nat.lt_two_pow_self (n := j); omega)

lemma has_window (hu : |u| < 1) :
    ∃ m : ℕ, ((-window m:ℚ):ℝ) < u ∧ u < (window m:ℝ) ∧
      edgeBound (-window m) (window m) < 1 := by
  have ht : Tendsto (fun m => (window m:ℝ)) atTop (𝓝 1) := by
    simpa only [window,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat,mul_zero,sub_zero] using
      (noise_limit.const_mul (3/4:ℝ)).const_sub 1
  obtain ⟨m,hm⟩ := (ht.eventually (lt_mem_nhds hu)).exists
  refine ⟨m,?_,(abs_lt.mp hm).2,?_⟩
  · rw [Rat.cast_neg]
    exact (abs_lt.mp hm).1
  · rw [edgeBound,Rat.cast_neg,abs_neg,max_self,abs_of_pos ((abs_nonneg u).trans_lt hm)]
    simp only [window,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
    exact sub_lt_self _ (mul_pos (by norm_num) (noise_pos m))

lemma windows_success {j m n : ℕ} (h : m ≤ j) (ok : check o ε (attempt o ε n m) = true) :
    check o ε (windows o ε n j) = true := by
  induction j with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ok
  | succ j ih =>
    simp only [windows]
    split
    · assumption
    next h' =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact ok
      exact False.elim (h' (ih (Nat.le_of_lt_succ hlt)))

lemma attempt_order (o : Oracle) (ε : ℚ) (n m : ℕ) :
    (attempt o ε n m).N = n ∧ (attempt o ε n m).k = bits n := by
  simp only [attempt]
  split
  · exact scan_order _ _ _ _
  · exact ⟨rfl,rfl⟩

lemma windows_order (o : Oracle) (ε : ℚ) (n m : ℕ) :
    (windows o ε n m).N = n ∧ (windows o ε n m).k = bits n := by
  induction m with
  | zero => exact attempt_order o ε n 0
  | succ m ih =>
    simp only [windows]
    split
    · exact ih
    · exact attempt_order _ _ _ _

theorem stage_order (o : Oracle) (ε : ℚ) (j : ℕ) :
    (stage o ε j).N = stageOrder j ∧ (stage o ε j).k = bits (stageOrder j) :=
  windows_order _ _ _ _

/-- All sufficiently late stages return a passing rational certificate.
The convergence argument uses the accuracy contract at each stage and
allows the coefficient approximations to change with precision. -/
theorem Accurate.stage_eventually (H : Accurate o a T) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) (hε : 0 < ε) :
    ∀ᶠ j in atTop, check o ε (stage o ε j) = true := by
  obtain ⟨m,hl,hr,hq⟩ := has_window hu
  have hc := stageOrder_limit.eventually (H.crosses_eventually D hu ht hl hr hq)
  have hs := stageOrder_limit.eventually (H.scan_eventually D hu ht hε hl hr hq)
  filter_upwards [eventually_ge_atTop m,hc,hs] with j hj hj₁ hj₂
  refine windows_success hj ?_
  simpa only [attempt,hj₁,ite_true] using hj₂

end Search

end ThreeBody.Space
