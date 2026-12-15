module

public import ThreeBody.SpaceFlyoutReduceSeal
public import ThreeBody.SpaceFlyoutWaveMemo
public import ThreeBody.SpaceFlyoutWaveQueries

/-! # Closing a coefficient certificate on the selected physical velocity -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
open Enclosures
variable {p k : ℝ} {n i : ℕ} {l r : ℚ} {f : Wave.Numerical.Formula} {d : Wave.Numerical.Request}
  {C : Config} {b : Ball}

/-- The direct evaluator has no array cache. This makes it suitable for
reduction in the kernel. -/
def trial (f : Wave.Numerical.Formula) (d : Wave.Numerical.Request) (n : ℕ) : ℕ → Ball
  | 0 => seed n
  | i+1 =>
    let b := trial f d n i
    let u := direct n (d.velocity n b) b
    minus (margin n f.price) (u.evaluate n f.poly)

lemma trial_eq (f : Wave.Numerical.Formula) (d : Wave.Numerical.Request) (n i : ℕ) :
    trial f d n i = f.iterate d n i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [trial,ih,direct_eq];rfl

def within (n : ℕ) (l r : ℚ) (b : Ball) : Bool :=
  decide (l < readQ n (lower b)) && decide (readQ n (upper b) < r)

lemma within_ok (hw : within n l r b = true) (hb : Holds n b k) :
    (l:ℝ) < k ∧ k < (r:ℝ) := by
  rw [within,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hw
  constructor
  · refine lt_of_lt_of_le ?_ hb.left
    rw [←readQ_eq]
    exact_mod_cast hw.1
  · refine lt_of_le_of_lt hb.right ?_
    rw [←readQ_eq]
    exact_mod_cast hw.2

theorem signed_zero (h : Priced C f) (hp : C.speed.Allows p)
    (hk : Slow.selects p k) : f.Sound p k := by
  have he := hk.target_eq
  obtain ⟨D,f₀,g⟩ := hk
  have hf := h g.fast hp (g.tiny_k.trans (by norm_num))
  rw [he,sub_zero] at hf
  exact hf

theorem enclose (h : Priced C f) (hp : C.speed.Allows p)
    (hk : Slow.selects p k) (hd : d.Matches n p k) (hn : 0 < n)
    (hw : within n l r (trial f d n i) = true) :
    (l:ℝ) < k ∧ k < (r:ℝ) := by
  rw [trial_eq] at hw
  exact within_ok hw (Formula.iterate_ok hk hd hn (signed_zero h hp hk) i)

end Tidal.Shooting.Reduce

end ThreeBody.Space
