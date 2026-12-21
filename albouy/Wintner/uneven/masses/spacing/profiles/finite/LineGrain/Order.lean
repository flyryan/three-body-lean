module

public import LineGrain.Cap

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]


abbrev PS (K : Type) [Field K] := PowerSeries (Biv K)

/-- A coefficient of index i can involve two powers of the clock for
each degree in the scales, with at least k units of index left over. -/
def Budget (k : ℤ) (x : PS K) : Prop := ∀ i : ℕ, Cap ((i:ℤ)-k) (coeff i x)

namespace Budget
variable {k l m : ℤ} {x y : PS K}
omit [CharZero K]

theorem zero (k : ℤ) : Budget k (0:PS K) := by
  intro i
  rw [map_zero]
  exact Cap.zero _

theorem drop (e : Budget k x) (h : l≤k) : Budget l x :=
  fun i => (e i).raise (by omega)

theorem add (e : Budget k x) (f : Budget k y) : Budget k (x+y) := by
  intro i
  rw [map_add]
  exact (e i).add (f i)

theorem sub (e : Budget k x) (f : Budget k y) : Budget k (x-y) := by
  intro i
  rw [map_sub]
  exact (e i).sub (f i)

theorem neg (e : Budget k x) : Budget k (-x) := by
  simpa only [zero_sub] using (zero k).sub e

theorem sum {J : Type} (s : Finset J) {f : J→PS K} (e : ∀ i∈s,Budget k (f i)) :
    Budget k (∑ i∈s,f i) := by
  intro n
  rw [map_sum]
  exact Cap.sum _ fun i h=>e i h n

theorem prod (e : Budget k x) (f : Budget l y) (a : m≤k+l) :
    Budget m (x*y) := by
  intro n
  rw [times,LineScale.cv]
  apply Cap.sum
  intro i h
  have:=mem_range.mp h
  exact (e i).prod (f (n-i)) (by omega)

theorem mul (e : Budget k x) (f : Budget l y) : Budget (k+l) (x*y) :=
  e.prod f le_rfl

theorem sq (e : Budget k x) : Budget (k+k) (x^2) := by rw [pow_two];exact e.mul e

theorem factor {a : Biv K} (e : Cap l a) (f : Budget k x) (s : l+m≤k) :
    Budget m (C a*x) := by
  intro i
  rw [coeff_C_mul]
  exact e.prod (f i) (by omega)

theorem pin_mul (a : K) (f : Budget k x) : Budget k (C (pin a)*x) :=
  factor (Cap.point a) f (by omega)

theorem clock : Budget 1 (X:PS K) := by
  intro i
  by_cases a : i=1
  · subst i
    simpa using (Cap.one : Cap 0 (1:Biv K))
  rw [coeff_X]
  split
  · omega
  exact Cap.zero _

theorem one : Budget 0 (1:PS K) := by
  intro i
  by_cases a : i=0
  · subst i;simpa using (Cap.one : Cap 0 (1:Biv K))
  rw [coeff_one]
  split
  · omega
  exact Cap.zero _

end Budget

end

end LineGrain
