module

public import ThreeBody.SpaceTightLocal

/-! # An error budget of nine guard bits plus one bit per sixteen steps -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Steps
variable {M : Masses} {e s t u : ℝ} {z : ℝ → Phase} {v w : ℝ → Sphere}
  {A B : Sphere} {N j m p : ℕ} {angles : ℕ → ℝ} {Y : ℕ → Sphere}

theorem tight_propagate (hv : Bounded M e v) (hs : ∀ s, sq (v s) = 1)
    (hu : ∀ i < m, |angles i| ≤ 1/2) (hy : Rounded M e (v 0) angles Y (tightTerms p m) m)
    (hj : j ≤ m) :
    dev (v (elapsed (width M e) angles j) - Y j) ≤ allowance (tightTerms p m) j := by
  induction j with
  | zero =>
    rw [elapsed,allowance_first]
    exact (dev_block _).trans (mul_le_mul_of_nonneg_left hy.initial (by norm_num))
  | succ j ih =>
    rw [elapsed,allowance_step]
    have h := ih (Nat.le_of_succ_le hj)
    have hd := h.trans (allowance_small (Nat.le_of_succ_le hj) p)
    exact (tight_local hv (hs _) (hu j hj) hd _ (hy.step j hj)).trans
      (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)

/-- Works from any unit state of the bounded flow. Binary encounters do
not require a change of error norm, number of terms, or step direction. -/
theorem tight_control (hv : Bounded M e v) (hs : ∀ s, sq (v s) = 1)
    (hu : ∀ i < m, |angles i| ≤ 1/2) (hy : Rounded M e (v 0) angles Y (tightTerms p m) m)
    (hj : j ≤ m) :
    ‖v (elapsed (width M e) angles j) - Y j‖ < (1/2:ℝ)^p :=
  ((block_dev _).trans (tight_propagate hv hs hu hy hj)).trans_lt
    ((allowance_bound hj p).trans_le
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)))

theorem tight_budget (H : Run M e z)
    (hu : ∀ i < m, |angles i| ≤ 1/2)
    (hy : Rounded M e (pack (z 0) 0) angles Y (tightTerms p m) m) (hj : j ≤ m) :
    ‖globe M e z (elapsed (width M e) angles j) - Y j‖ < (1/2:ℝ)^p := by
  rw [← H.globe_zero] at hy
  exact tight_control (bounded_globe H) (fun _ => sq_pack _ _) hu hy hj

theorem tight_exact (H : Run M e z)
    (hu : ∀ i < m, |angles i| ≤ 1/2) (p : ℕ) (hj : j ≤ m) :
    ‖globe M e z (elapsed (width M e) angles j) -
      chain M e (tightTerms p m) angles (pack (z 0) 0) j‖ < (1/2:ℝ)^p :=
  tight_budget H hu (exact_chain _ _ _ _ _ _) hj

theorem twenty_tight : tightTerms 80 20 = 91 ∧ 20 * tightTerms 80 20 = 1820 := by
  exact ⟨rfl,rfl⟩

end Steps

end ThreeBody.Space
