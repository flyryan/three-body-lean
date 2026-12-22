import FastOriginFinal

/-! Integer circuits for exponential Taylor coefficients. Multiplication
uses repeated Leibniz; the entries are derivatives, not divided powers. -/
namespace Three.OneJet

abbrev Slot := Fin 15
abbrev Row (R : Type) := Slot → R

inductive Expr where
  | var (i : Slot)
  | plus (a b : Expr)
  | times (a b : Expr)
  | scale (z : ℤ) (a : Expr)

namespace Expr
instance : Add Expr := ⟨plus⟩
instance : Mul Expr := ⟨times⟩
instance : SMul ℤ Expr := ⟨scale⟩

variable {R : Type} [CommRing R]

def read (x : Row R) : Expr → R
  | var i => x i
  | plus a b => read x a + read x b
  | times a b => read x a * read x b
  | scale z a => z * read x a

lemma map {S : Type} [CommRing S] (f : R →+* S) (x : Row R) (e : Expr) :
    f (read x e) = read (f ∘ x) e := by
  induction e <;> simp [read, *]

def product (a b : ℕ → Expr) : ℕ → Expr
  | 0 => a 0 * b 0
  | n+1 => product (fun i => a (i+1)) b n + product a (fun i => b (i+1)) n

def series (x : Slot → ℕ → Expr) : Expr → ℕ → Expr
  | var i => x i
  | plus a b => fun n => series x a n + series x b n
  | times a b => product (series x a) (series x b)
  | scale z a => fun n => scale z (series x a n)

def stages (F : Row Expr) : ℕ → Slot → ℕ → Expr
  | 0, i, _ => var i
  | _+1, i, 0 => var i
  | k+1, i, n+1 => series (stages F k) (F i) n

variable {D : R → R} (d : Law D)
include d

private lemma sum_iter (a b : R) (n : ℕ) : D^[n] (a+b) = D^[n] a + D^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,d.add]

private lemma scale_iter (z : ℤ) (a : R) (n : ℕ) : D^[n] (z*a) = z*D^[n] a := by
  let f : R →+ R := ⟨⟨D,d.zero⟩,d.add⟩
  have h : D (z : R) = 0 := by
    simpa [f,d.one] using map_zsmul f z (1:R)
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,prodD d,h,zero_mul,zero_add]

private lemma product_read (x : Row R) (a b : ℕ → Expr) (u v : R) (n : ℕ)
    (p : ∀ i ≤ n, read x (a i) = D^[i] u) (q : ∀ i ≤ n, read x (b i) = D^[i] v) :
    read x (product a b n) = D^[n] (u*v) := by
  induction n generalizing a b u v with
  | zero => exact congrArg₂ (· * ·) (p 0 le_rfl) (q 0 le_rfl)
  | succ n ih =>
    rw [product,show ∀ a b, read x (a+b) = read x a + read x b from fun _ _ => rfl,
      Function.iterate_succ_apply,prodD d,sum_iter d]
    exact congrArg₂ (· + ·)
      (ih _ _ _ _ (fun i h => p (i+1) (by omega)) (fun i h => q i (by omega)))
      (ih _ _ _ _ (fun i h => p i (by omega)) (fun i h => q (i+1) (by omega)))

lemma series_read (x : Row R) (y : Slot → ℕ → Expr) (n : ℕ)
    (h : ∀ i j, j ≤ n → read x (y i j) = D^[j] (x i)) (e : Expr) :
    read x (series y e n) = D^[n] (read x e) := by
  induction e generalizing n with
  | var i => exact h i n le_rfl
  | plus a b p q =>
    simp only [series,show ∀ a b, read x (a+b) = read x a + read x b from fun _ _ => rfl,
      read,p n h,q n h,sum_iter d]
  | times a b p q =>
    exact product_read d x _ _ (read x a) (read x b) n
      (fun i hi => p i fun j k hk => h j k (hk.trans hi))
      (fun i hi => q i fun j k hk => h j k (hk.trans hi))
  | scale z a p => rw [series,read,p n h,read,scale_iter d]

theorem stages_read (F : Row Expr) (x : Row R) (f : ∀ i, D (x i) = read x (F i))
    (k : ℕ) (i : Slot) (n : ℕ) (hn : n ≤ k) :
    read x (stages F k i n) = D^[n] (x i) := by
  induction k generalizing i n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hn; rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [stages,Function.iterate_succ_apply,f]
      exact series_read d x _ _ (fun j l hl => ih j l (by omega)) _

end Expr
end Three.OneJet
