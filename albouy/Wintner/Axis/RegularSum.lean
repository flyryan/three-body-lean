module

public import Axis.Cluster

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


namespace Rest

theorem point (R : Rest ι B) (h : Zone v B) (i : ι) (hi : i∈R.set) (l : v y≤1) :
    v (R.z t y i-R.a i) ≤ v t := by
  rw [z,add_sub_cancel_left]
  exact noAmplify (v.map_add_le (h.le (R.hb i hi)) (boundedMul (h.le (R.hc i hi)) l)) le_rfl

variable [CharZero E] [IsAlgClosed E]
theorem F_error (R : Rest ι B) (h : Zone v B) (a : v t<1) (b : v y≤1) :
    v (R.F v t y-R.val₀) ≤ v t := by
  apply errors
  intro i hi
  rw [←mul_sub]
  have p := R.point (t:=t) h i hi b
  exact noAmplify (h.le (R.hw i hi)) (((R.ha i hi).approx h (p.trans_lt a)).error.trans p)
theorem G_error (R : Rest ι B) (h : Zone v B) (a : v t<1) (b : v y≤1) :
    v (R.G v t y-R.der₀) ≤ v t := by
  apply errors
  intro i hi
  rw [←mul_sub_one]
  have p := R.point (t:=t) h i hi b
  exact noAmplify (h.le (B.mul_mem (R.hw i hi) (R.hc i hi)))
    (((R.ha i hi).deriv h (p.trans_lt a)).error.trans p)

theorem F_bound (R : Rest ι B) (h : Zone v B) (a : v t<1) (b : v y≤1) :
    v (R.F v t y) ≤ 1 := mild ((R.F_error h a b).trans_lt a) (h.le R.val_fixed)
theorem G_bound (R : Rest ι B) (h : Zone v B) (a : v t<1) (b : v y≤1) :
    v (R.G v t y) ≤ 1 := mild ((R.G_error h a b).trans_lt a) (h.le R.der_fixed)

theorem chord (R : Rest ι B) (h : Zone v B) (a : v t<1) (b : v y≤1) :
    v (R.F v t y-t*y*R.G v t y-R.F v t 0) ≤ (v t*v y)^2 := by
  unfold F G
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply errors
  intro i hi
  have p := R.point (t:=t) h i hi b
  have p' := R.point (t:=t) h i hi bzero
  have d : R.z t y i-R.z t 0 i=R.c i*(t*y) := by unfold z;ring
  have n : v (R.z t y i-R.z t 0 i) ≤ v t*v y := by
    rw [d];exact noAmplify (h.le (R.hc i hi)) (map_mul _ _ _).le
  have e := (R.ha i hi).chord h (p.trans_lt a) (p'.trans_lt a)
  have q := noAmplify (h.le (R.hw i hi)) (e.trans (pow_le_pow_left₀ zero_le n 2))
  rw [d] at q
  convert q using 2; ring

theorem yz_error (R : Rest ι B) (h : Zone v B) (a : v t<1) (b : v y≤1) :
    v (R.F v t y-R.F v t 0) ≤ v t*v y := by
  have e := R.chord h a b
  rw [sub_right_comm] at e
  have m := weaker (mul_le_one' a.le b) (by decide : 1≤2)
  rw [pow_one] at m
  exact keep (e.trans m) (noAmplify' (map_mul _ _ _).le (R.G_bound h a b))

theorem linear_error (R : Rest ι B) (h : Zone v B) (a : v t<1) :
    v (R.F v t 0-(R.val₀+R.linear*t)) ≤ v t^2 := by
  unfold F val₀ linear
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply errors
  intro i hi
  have p := R.point (t:=t) h i hi bzero
  have n : v (R.a i-R.a i)<1 := by simp
  have z₀ : res v (R.a i) (R.a i)=1 := by
    have k := (R.ha i hi).root h n
    have e := k.error
    rw [sub_self,map_zero] at e
    by_contra f
    exact (v.pos_iff.mpr (sub_ne_zero.mpr f)).not_ge e
  have e := (R.ha i hi).chord h n (p.trans_lt a)
  rw [v.map_sub_swap (R.a i) _,reg,dg,z₀,inv_one,one_pow] at e
  have q := bneg (noAmplify (h.le (R.hw i hi)) (e.trans (pow_le_pow_left₀ zero_le p 2)))
  convert q using 2
  unfold z; ring
end Rest
end Axis
