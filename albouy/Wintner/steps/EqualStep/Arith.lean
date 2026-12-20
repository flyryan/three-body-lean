module

public import EqualStep.Product
public import EqualStep.Addition

@[expose] public section
namespace EqualStep.Pack
open Finset

variable {s : Site} {X : List ℝ} {x y : Wire} {r t : ℝ}

def sub (x y : Wire) := total x (neg y)
def mulQ (s : Site) (a : ℤ) (b : ℕ) (x : Wire) :=
  times s (mono s 0 a b) x
def scale (s : Site) (a : ℤ) (x : Wire) := times s (constant s a) x
def combine (s : Site) (f : ℕ→Wire) : ℕ→Wire
  | 0 => constant s 0
  | n+1 => total (combine s f n) (f n)

def powW (s : Site) (x : Wire) : ℕ→Wire
  | 0 => constant s 1
  | n+1 => times s (powW s x n) x

lemma Sound.diff (a : Sound s X x r) (b : Sound s X y t) :
    Sound s X (sub x y) (r-t) := by
  rw [sub_eq_add_neg]
  exact a.add b.minus

lemma Sound.fraction (h : Sound s X x r) (a : ℤ) (b : ℕ) :
    Sound s X (mulQ s a b x) ((a:ℝ)/b*r) := by
  simpa only [mulQ,tag_zero,mul_one] using (atom s X 0 a b).multiply h

lemma Sound.scaleBy (h : Sound s X x r) (a : ℤ) :
    Sound s X (scale s a x) ((a:ℝ)*r) :=
  (const _ _ a).multiply h

lemma Sound.pow (h : Sound s X x r) (n : ℕ) : Sound s X (powW s x n) (r^n) := by
  induction n with
  | zero => simpa [powW] using const s X 1
  | succ n ih => rw [pow_succ]; exact ih.multiply h

lemma Sound.sum {f : ℕ→Wire} {g : ℕ→ℝ} (n : ℕ)
    (h : ∀ i,n>i → Sound s X (f i) (g i)) :
    Sound s X (combine s f n) (∑ i ∈ range n,g i) := by
  induction n with
  | zero => simpa [combine] using const s X 0
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih fun i w => h i (w.trans (Nat.lt_succ_self n))).add (h _ (Nat.lt_succ_self n))

lemma Sound.congr (h : Sound s X x r) (e : r=t) : Sound s X x t := e ▸ h

lemma Sound.zero (s : Site) (X : List ℝ) : Sound s X (constant s 0) 0 := by
  simpa using const s X 0

lemma Sound.unit (s : Site) (X : List ℝ) : Sound s X (constant s 1) 1 := by
  simpa using const s X 1

lemma Sound.eq (a : Sound s X x r) (b : Sound s X y t)
    (k : vanishes s (sub x y)=true) : r=t :=
  sub_eq_zero.mp ((a.diff b).test k)

end EqualStep.Pack
