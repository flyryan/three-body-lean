module

public import Axis.Shifted

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


namespace Conflict
variable [CharZero E] [IsAlgClosed E]
variable (u : Conflict v A R ξ y P)
include u

theorem sharp_F (a : A.Ordinary) : v (A.F v (ξ^2) y) = v ξ^4 := by
  have p := u.small_y a (u.m₂ a)
  have q := u.nearF
  rw [u.k₁ a,zero_mul,zero_mul,zero_add] at q
  have n : v (A.k 2*(-5/32))=1 := by
    rw [map_mul,u.h.fixed (A.k_fixed 2) (u.k₂ a),neg_div,v.map_neg,
      exact_quot u.h 5 32,one_mul]
  apply lead_term (n:=4) u.pos u.r n
  refine err_trans (q.trans ?_) ?_
  · refine max_le (max_le (weaker u.r.le (by decide)) ?_) ?_
    · exact (mul_le_mul_right p _).trans_eq (pow_add _ 2 3).symm
    · have x := pow_le_pow_left₀ zero_le p 3
      rw [←pow_mul] at x
      exact x.trans (weaker u.r.le (by decide))
  rw [add_sub_cancel_left]
  have d := u.h.le (A.m_fixed 2)
  have x := boundedPow p 2
  rw [←pow_mul] at x
  exact noAmplify (by bnd u.h) (x.trans (weaker u.r.le (by decide)))

theorem smooth_F (a : A.Ordinary) :
    v (R.F v (ξ^2) y-P-R.linear*ξ^2) ≤ v ξ^4 := by
  have b := R.yz_error u.h u.tiny u.s.le
  rw [map_pow] at b
  have c := R.linear_error u.h u.tiny
  rw [u.initial a,map_pow,←pow_mul] at c
  have p := u.small_y a (u.m₂ a)
  rw [sub_sub]
  apply err_trans _ c
  exact b.trans ((mul_le_mul_right p _).trans
    ((pow_add _ 2 3).symm.le.trans (weaker u.r.le (by decide))))

theorem skew (a : A.Ordinary) : False := by
  have q := u.sharp_F a
  rw [u.F_eq,pow_succ' (v ξ) 3] at q
  have c := mul_left_cancel₀ u.pos.ne' q
  have e := u.smooth_F a
  by_cases z : R.linear=0
  · rw [z,zero_mul,sub_zero,c] at e
    exact (lower u.r u.pos (by decide : 3<4)).not_ge e
  have g : v (R.linear*ξ^2)=v ξ^2 := by
    rw [map_mul,u.h.fixed R.linear_fixed z,one_mul,map_pow]
  have n := same_of_error e ((lower u.r u.pos (by decide : 2<4)).trans_eq g.symm)
  rw [g,c] at n
  exact (lower u.r u.pos (by decide : 2<3)).ne n

end Conflict
end Axis
