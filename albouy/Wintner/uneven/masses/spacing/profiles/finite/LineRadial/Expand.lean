module

public import LineScale.Response
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]


variable {R : Type} [CommRing R]
def row (v : R⟦X⟧) : Series R := fun n => coeff n v

lemma times (x y : R⟦X⟧) (i : ℕ) : coeff i (x*y)=cv (row x) (row y) i := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

def θ (x : R⟦X⟧) := d⁄dX x * X

lemma theta (x : R⟦X⟧) (i : ℕ) : coeff i (θ x)= (i:R)*coeff i x := by
  cases i with
  | zero => simp [θ]
  | succ n =>
    rw [θ,←pow_one (X : R⟦X⟧),coeff_mul_X_pow,coeff_derivative]
    push_cast
    ring1

lemma product_theta (x y : R⟦X⟧) : θ (x*y)=x*θ y+y*θ x := by
  simp only [θ,Derivation.leibniz,smul_eq_mul]
  ring1

lemma theta_ext {x y : K⟦X⟧} (e : θ x=θ y) (c : constantCoeff x=constantCoeff y) :
    x=y := by
  apply PowerSeries.ext
  intro i
  by_cases h : i=0
  · simpa only [h, coeff_zero_eq_constantCoeff_apply] using c
  · have a:=congrArg (coeff i) e
    rw [theta,theta] at a
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h) a

lemma zero_theta : θ (1 : R⟦X⟧)=0 := by simp [θ]

def eq (r : ℕ) (t f : R⟦X⟧) := 2*(t*θ f)+r*(θ t*f)

lemma expand_eq (r : ℕ) (t f : R⟦X⟧) (i : ℕ) :
    coeff i (eq r t f)=
      ∑ j∈range (i+1), (2*((i-j:ℕ):R)+r*(j:R))*coeff j t*coeff (i-j) f := by
  rw [eq,map_add,coeff_ofNat_mul,coeff_natCast_mul,times,times,cv,cv,
    mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [row,theta]
  ring1

lemma factor (r : ℕ) {t : K⟦X⟧} (t0 : coeff 0 t=1) (f : K⟦X⟧) (i : ℕ) :
    coeff i (eq r t f)=2*(i:K)*(coeff i f - invStep r (row t) (row f) i) := by
  rw [expand_eq,sum_range_succ',invStep,sub_neg_eq_add,mul_add,mul_sum,add_comm,
    t0,Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  have e : (i:K) ≠ 0:=Nat.cast_ne_zero.mpr
    (Nat.pos_of_ne_zero (by have:=mem_range.mp hj;omega : i ≠ 0)).ne'
  rw [part,row,row]
  field_simp

lemma radial (r : ℕ) {t f : K⟦X⟧} (t0 : coeff 0 t=1) :
    eq r t f=0 ↔ ∀ i,0 < i → coeff i f=invStep r (row t) (row f) i := by
  have h (i : ℕ) (b : 0 < i) : 2*(i:K) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr b.ne')
  constructor
  · intro e i b
    have c:=factor r t0 f i
    rw [e,map_zero] at c
    exact sub_eq_zero.mp ((mul_eq_zero.mp c.symm).resolve_left (h i b))
  · intro e
    apply PowerSeries.ext
    intro i
    rw [factor r t0,map_zero]
    rcases i.eq_zero_or_pos with b|b
    · rw [b,Nat.cast_zero,mul_zero,zero_mul]
    · rw [e i b,sub_self,mul_zero]

end

end LineRadial
