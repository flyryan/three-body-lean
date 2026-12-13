module

public import ThreeBody.SpatialNumbers

/-! # Reading both endpoints of an integer interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def lower (a : Ball) := a.mid - a.rad
def upper (a : Ball) := a.mid + a.rad
def span (l u : ℤ) : Ball := ⟨l,u-l⟩

lemma holds_span {n : ℕ} {l u : ℤ} {x : ℝ}
    (ha : read n l ≤ x) (hb : x ≤ read n u) : Holds n (span l u) x := by
  simp only [Holds,span,read_sub,abs_of_nonneg (sub_nonneg.mpr ha)]
  exact sub_le_sub hb le_rfl

lemma centered_span {l u : ℕ → ℤ} {x : ℝ} {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hl : ∀ n, a n ≤ read n (l n) ∧ read n (l n) ≤ x)
    (hu : ∀ n, x ≤ read n (u n) ∧ read n (u n) ≤ b n) :
    Rep (fun n => span (l n) (u n)) x := by
  have h (n : ℕ) := holds_span (hl n).2 (hu n).1
  refine ⟨h,squeeze_zero (g := fun n => b n - a n) (fun n => (h n).nonneg) ?_ ?_⟩
  · intro n
    simp only [span,read_sub]
    exact sub_le_sub (hu n).2 (hl n).1
  · simpa only [sub_self] using hb.sub ha

variable {n : ℕ} {x : ℝ} {v : Name} {a : Ball}

lemma Holds.left (h : Holds n a x) : read n (lower a) ≤ x := by
  rw [lower,read_sub]
  linarith [(abs_le.mp h).1]

lemma Holds.right (h : Holds n a x) : x ≤ read n (upper a) := by
  rw [upper,read_add]
  linarith [(abs_le.mp h).2]

lemma Rep.left (h : Rep v x) :
    Tendsto (fun n => read n (lower (v n))) atTop (𝓝 x) := by
  simpa only [lower,read_sub,sub_zero] using h.center.sub h.small

lemma Rep.right (h : Rep v x) :
    Tendsto (fun n => read n (upper (v n))) atTop (𝓝 x) := by
  simpa only [upper,read_add,add_zero] using h.center.add h.small

lemma read_pos_iff (n : ℕ) (z : ℤ) : 0 < read n z ↔ 0 < z := by
  simp [read,mul_pos_iff_of_pos_right (gap_pos n)]

lemma Rep.positive (h : Rep v x) (hx : 0 < x) :
    ∀ᶠ n in atTop, 0 < lower (v n) := by
  filter_upwards [h.left.eventually (lt_mem_nhds hx)] with n hn
  exact (read_pos_iff n _).mp hn

end ThreeBody.Space.Enclosures
