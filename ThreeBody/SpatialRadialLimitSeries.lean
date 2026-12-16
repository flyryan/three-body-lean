module

public import ThreeBody.SpatialRadialLimitRows
public import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Euler derivatives and the two endpoints of a series product -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

open PowerSeries
abbrev Series := PowerSeries ℝ

def δ (u : Series) : Series := PowerSeries.X * PowerSeries.derivative u
def row (u : Series) (n : ℕ) := coeff n u

lemma atδ (u : Series) (n : ℕ) : coeff n (δ u)=(n:ℝ)*coeff n u := by
  cases n with
  | zero => rw [δ,coeff_zero_X_mul,Nat.cast_zero,zero_mul]
  | succ n => rw [δ,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma pair (u v : Series) (n : ℕ) :
    coeff n (u*v)=convolution (row u) (row v) n := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

lemma split_pair (u v : Series) (hn : 0<n) :
    coeff n (u*v)=coeff n u*coeff 0 v+coeff 0 u*coeff n v+mid (row u) (row v) n := by
  rw [pair,ends _ _ hn]
  rfl

lemma two (u : Series) (n : ℕ) : coeff n (2*u)=2*coeff n u := by
  rw [two_mul,map_add,two_mul]

lemma at_zero (u v : Series) : coeff 0 (u*v)=coeff 0 u*coeff 0 v := by
  rw [coeff_zero_eq_constantCoeff,map_mul]

lemma add (u v : Series) : δ (u+v)=δ u+δ v := by
  rw [δ,δ,δ,map_add,mul_add]

lemma sub (u v : Series) : δ (u-v)=δ u-δ v := by
  rw [δ,δ,δ,map_sub,mul_sub]

lemma mul (u v : Series) : δ (u*v)=δ u*v+u*δ v := by
  rw [δ,δ,δ,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

lemma twice (u : Series) : δ (2*u)=2*δ u := by rw [two_mul,add,two_mul]

lemma constant {u : Series} (hu : δ u=0) (h₀ : coeff 0 u=1) : u=1 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n=0
  · subst n
    rw [h₀,coeff_one,ite_eq_left rfl]
  rw [coeff_one,ite_eq_right hn]
  have ht := congrArg (coeff n) hu
  rw [atδ,map_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hn)

lemma vanish {u : Series} (hu : δ u+2*u=0) : u=0 := by
  apply PowerSeries.ext
  intro n
  have ht := congrArg (coeff n) hu
  rw [map_add,atδ,two,map_zero,←add_mul] at ht
  rw [map_zero]
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
