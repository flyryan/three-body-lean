module

public import ThreeBody.SpatialSignalLaunch

/-! # Comparing two finite lists of ordinary derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

abbrev Trace := ℝ → ℝ

variable {a b c d : Trace} {m n : ℕ}

def Regular (n : ℕ) (a : Trace) : Prop :=
  ∀ k < n, ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (iteratedDeriv k a) t

/-- Equality of derivatives in physical time up to and including n.
The regularity fields justify every use of the derivative. -/
structure Same (n : ℕ) (a b : Trace) : Prop where
  left : Regular n a
  right : Regular n b
  jets : ∀ k ≤ n, iteratedDeriv k a 0 = iteratedDeriv k b 0

lemma Regular.lower (h : Regular n a) (hm : m ≤ n) : Regular m a :=
  fun i hi => h i (hi.trans_le hm)

lemma Regular.diff (h : Regular (n+1) a) : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t := by
  simpa using h 0 (Nat.zero_lt_succ _)

lemma Regular.shift (h : Regular (n+1) a) : Regular n (deriv a) := by
  intro k hk
  simpa only [iteratedDeriv_succ'] using h (k+1) (Nat.succ_lt_succ hk)

lemma Regular.up (h : Regular n (deriv a))
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t) : Regular (n+1) a := by
  intro k hk
  cases k with
  | zero => simpa using hd
  | succ k => rw [iteratedDeriv_succ']; exact h k (Nat.lt_of_succ_lt_succ hk)

theorem Same.lower (h : Same n a b) (hm : m ≤ n) : Same m a b :=
  ⟨h.left.lower hm,h.right.lower hm,fun i hi => h.jets i (hi.trans hm)⟩

lemma Same.value (h : Same n a b) : a 0 = b 0 := by simpa using h.jets 0 (Nat.zero_le _)

lemma Same.drop (h : Same (n+1) a b) : Same n a b := h.lower (Nat.le_succ _)

lemma Same.shift (h : Same (n+1) a b) : Same n (deriv a) (deriv b) := by
  refine ⟨h.left.shift,h.right.shift,fun k hk => ?_⟩
  simpa only [iteratedDeriv_succ'] using h.jets (k+1) (Nat.succ_le_succ hk)

lemma Same.up (h : Same n (deriv a) (deriv b)) (he : a 0 = b 0)
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ b t) : Same (n+1) a b := by
  refine ⟨h.left.up ha,h.right.up hb,?_⟩
  intro k hk
  cases k with
  | zero => simpa using he
  | succ k => simpa only [iteratedDeriv_succ'] using h.jets k (Nat.le_of_succ_le_succ hk)

lemma Same.zero (h : a 0 = b 0) : Same 0 a b := by
  refine ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ hi => (Nat.not_lt_zero _ hi).elim,?_⟩
  intro k hk
  simpa [Nat.eq_zero_of_le_zero hk] using h

end ThreeBody.Space.Sides
