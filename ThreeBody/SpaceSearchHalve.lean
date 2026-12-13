module

public import ThreeBody.SpaceSearchHorner

/-! # Bounded halving with a separate stopping test -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

def subLeft (l r : ℚ) : Ordering → ℚ
  | .lt => l
  | .gt => (l+r)/2
  | .eq => (3*l+r)/4

def subRight (l r : ℚ) : Ordering → ℚ
  | .lt => (l+r)/2
  | .gt => r
  | .eq => (l+3*r)/4

def nextBox (o : Oracle) (b : Box) : Box :=
  let s := direction o b
  ⟨subLeft b.l b.r s, subRight b.l b.r s, b.N, b.k⟩

def walk (o : Oracle) (b : Box) : ℕ → Box
  | 0 => b
  | n+1 => nextBox o (walk o b n)

lemma walk_succ (o : Oracle) (b : Box) (n : ℕ) :
    walk o b (n+1) = walk o (nextBox o b) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,walk]

lemma half_width (l r : ℚ) (s : Ordering) :
    subRight l r s - subLeft l r s = (r-l)/2 := by
  cases s <;> simp only [subRight,subLeft] <;> ring

lemma walk_width (o : Oracle) (b : Box) (n : ℕ) :
    (walk o b n).r - (walk o b n).l = (b.r-b.l) * (1/2:ℚ)^n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,nextBox,half_width,ih,pow_succ]
    ring

def finish (o : Oracle) (ε : ℚ) (b : Box) : Bool :=
  decide (b.r-b.l < ε) && check o ε b

/-- Each pass makes one interior comparison. Results from an exhausted
pass must be checked before use, just like other proposed boxes. -/
def scan (o : Oracle) (ε : ℚ) : ℕ → Box → Box
  | 0, b => b
  | d+1, b => if finish o ε b then b else scan o ε d (nextBox o b)

lemma finish_ok {o : Oracle} {ε : ℚ} {b : Box} (h : finish o ε b = true) :
    check o ε b = true :=
  (Bool.and_eq_true_iff.mp h).2

lemma scan_success {o : Oracle} {ε : ℚ} {b : Box} {d m : ℕ} (hm : d ≤ m)
    (h : finish o ε (walk o b d) = true) : check o ε (scan o ε m b) = true := by
  induction m generalizing b d with
  | zero =>
    have hd : d = 0 := by omega
    subst d
    exact finish_ok h
  | succ m ih =>
    rw [scan]
    split
    next he => exact finish_ok he
    next he =>
      cases d with
      | zero => exact False.elim (he h)
      | succ d =>
        rw [walk_succ] at h
        exact ih (by omega : d ≤ m) h

lemma scan_order (o : Oracle) (ε : ℚ) (m : ℕ) (b : Box) :
    (scan o ε m b).N = b.N ∧ (scan o ε m b).k = b.k := by
  induction m generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [scan]
    split
    · exact ⟨rfl,rfl⟩
    · exact ih (nextBox o b)

end Search

end ThreeBody.Space
