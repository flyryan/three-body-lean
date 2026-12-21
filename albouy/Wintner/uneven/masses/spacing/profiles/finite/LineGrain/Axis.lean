module

public import LineGrain.Edge

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]


def bin (K : Type) [Field K] : ℕ→K
  | 0 => 1
  | n+1 => -((2*(2*n+2):ℕ):K)⁻¹*(2*((2*n:ℕ):K)+3*2)*bin K n

omit [CharZero K] in
lemma one_step (c : K) (j : ℕ) : coeff (j+1) (straight c) =
    if j=1 then strain c else 0 := by
  rw [straight,map_add,coeff_one,coeff_C_mul,coeff_X_pow]
  split_ifs <;> first | contradiction | omega | ring1

lemma radial_next (c : K) (n : ℕ) :
    coeff (2*n+2) (radialPart c) = -pin (((2*(2*n+2):ℕ):K)⁻¹)*
      ((2*((2*n:ℕ):Biv K)+3*2)*strain c*coeff (2*n) (radialPart c)) := by
  rw [radialPart,rec_step,sum_eq_single 1]
  · rw [one_step,ite_eq_left rfl,show 2*n+1-1=2*n by omega]
    change -pin (((2*(2*n+2):ℕ):K)⁻¹)*_=_
    norm_num
  · intro j _ tj
    rw [one_step,ite_eq_right tj,mul_zero,zero_mul]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

theorem radial_coeff (c : K) (n : ℕ) :
    coeff (2*n) (radialPart c)=pin (bin K n)*(strain c)^n := by
  induction n with
  | zero => rw [bin,radialPart,Nat.mul_zero,rec_zero,map_one,pow_zero,one_mul]
  | succ n h =>
    rw [show 2*(n+1)=2*n+2 by omega,radial_next,h,bin,pow_succ]
    simp only [map_mul,map_neg,map_add,map_natCast,map_ofNat]
    ring1

end

end LineGrain
