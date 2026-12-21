module

public import LineBuild.Screen

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]


/-- Twice the maximum total degree in squared scale parameters.
Negative budgets force the entire polynomial to vanish. -/
def Cap (k : ℤ) (x : Biv K) : Prop :=
  ∀ i j : ℕ, k < 2*((i:ℤ)+j) → ((x.coeff i).coeff j)=0

namespace Cap
variable {k l m : ℤ} {x y : Biv K}
omit [CharZero K]

theorem zero (k : ℤ) : Cap k (0 : Biv K) := by intro i j _;simp

theorem raise (e : Cap k x) (h : k≤l) : Cap l x :=
  fun i j r => e i j (h.trans_lt r)

theorem add (e : Cap k x) (t : Cap k y) : Cap k (x+y) := by
  intro i j h
  rw [Polynomial.coeff_add,Polynomial.coeff_add,e i j h,t i j h,zero_add]

theorem sub (e : Cap k x) (t : Cap k y) : Cap k (x-y) := by
  intro i j h
  rw [Polynomial.coeff_sub,Polynomial.coeff_sub,e i j h,t i j h,sub_zero]

theorem neg (e : Cap k x) : Cap k (-x) := by
  simpa only [zero_sub] using (zero k).sub e

theorem sum {J : Type} (s : Finset J) {f : J→Biv K} (e : ∀ i∈s,Cap k (f i)) :
    Cap k (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero _
  | @insert a s h ih =>
    rw [sum_insert h]
    exact (e _ (mem_insert_self _ _)).add (ih fun i m=>e i (mem_insert_of_mem m))

theorem mul (e : Cap k x) (t : Cap l y) : Cap (k+l) (x*y) := by
  intro i j h
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro a ha
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_eq_zero
  intro b hb
  by_cases p : k < 2*((a:ℤ)+b)
  · rw [e a b p,zero_mul]
  · have:=mem_range.mp ha
    have:=mem_range.mp hb
    rw [t (i-a) (j-b) (by omega),mul_zero]

theorem prod (e : Cap k x) (t : Cap l y) (s : k+l≤m) : Cap m (x*y) :=
  (e.mul t).raise s

theorem point (x : K) : Cap 0 (pin x) := by
  intro i j h
  by_cases e : i=0
  · have a : j≠0 := by omega
    simp [pin,Polynomial.coeff_C,e,a]
  · simp [pin,Polynomial.coeff_C,e]

theorem wide : Cap 2 (width K) := by
  intro i j h
  by_cases e : i=1
  · have a : j≠0:=by omega
    simp [width,Polynomial.coeff_X,Polynomial.coeff_one,e,a]
  · simp [width,Polynomial.coeff_X,Ne.symm e]

theorem high : Cap 2 (height K) := by
  intro i j h
  by_cases e : i=0
  · have a : j≠1:=by omega
    simp [height,Polynomial.coeff_X,e,Ne.symm a]
  · simp [height,Polynomial.coeff_C,e]

end Cap

namespace Cap
variable {k : ℤ}
omit [CharZero K]

theorem one : Cap 0 (1:Biv K) := by simpa only [map_one] using point (1:K)
theorem nat (n : ℕ) : Cap 0 (n:Biv K) := by simpa only [map_natCast] using point (n:K)
theorem two : Cap 0 (2:Biv K) := by simpa only [map_ofNat] using point (2:K)
theorem three : Cap 0 (3:Biv K) := by simpa only [map_ofNat] using point (3:K)

theorem times {z f : Biv K} (h : Cap 0 z) (e : Cap k f) : Cap k (z*f) :=
  h.prod e (by omega)

theorem minus {x : Biv K} (h : Cap k x) (e : k < 0) : x=0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [h i j (by omega),Polynomial.coeff_zero,Polynomial.coeff_zero]

end Cap

lemma issued (n : ℕ) : Cap 0 ((liftBank K).unit n) :=
  Cap.point _

end

end LineGrain
