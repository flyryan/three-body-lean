module

public import Axis.Direction

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


theorem compare_of_abs {n : ℕ} (l : r<1) (h : v (x-y)≤r^(n+1)) (b : v y≤r^n) :
    v x≤r^n :=
  keep (h.trans (weaker l.le (Nat.le_succ _))) b
theorem no_lead {n : ℕ} (l : v y<1) (p : 0<v y) (z : E)
    (u : z≠0 → v z=1) (e : v (x-z*y^n) ≤ v y^(n+1)) (f : v x ≤ v y^(n+1)) :
    z=0 := by
  by_contra bad
  rw [lead_term p l (u bad) e] at f
  exact (next_small l p).not_ge f

variable [CharZero E] [IsAlgClosed E]
namespace Conflict
variable (u : Conflict v A R ξ y P)
include u

theorem cubic_F (a : A.Ordinary) :
    v (A.F v (ξ^2) y-A.k 1*(3/4)*ξ^2) ≤ v ξ^3 := by
  have b : v y≤v ξ ∧ v (A.m 2*(3/8)*y^2) ≤ v ξ^3 := by
    rcases u.lead with ⟨-,m⟩|⟨-,m,n⟩
    · have p := u.small_y a m
      refine ⟨p.trans (by simpa only [pow_one] using weaker u.r.le (by decide : 1≤3)),?_⟩
      have d := u.h.le (A.m_fixed 2)
      apply noAmplify (by bnd u.h)
      exact (map_pow v y 2).le.trans ((by simpa only [pow_one] using weaker u.s.le (by decide : 1≤2) : v y^2≤v y).trans p)
    · exact ⟨u.other_y a m n, by rw [m,zero_mul,zero_mul,map_zero];exact zero_le⟩
  have k := u.h.le (A.k_fixed 2)
  have d : v (A.k 2*(-5/32)*ξ^4) ≤ v ξ^3 :=
    noAmplify (by bnd u.h) ((map_pow v ξ 4).le.trans (weaker u.r.le (by decide)))
  refine err_trans (u.nearF.trans ?_) ?_
  · exact max_le (max_le (weaker u.r.le (by decide))
      ((mul_le_mul_right b.1 _).trans_eq (pow_succ _ 2).symm))
        (pow_le_pow_left₀ zero_le b.1 3)
  · rw [add_sub_right_comm,add_sub_cancel_left]
    exact v.map_add_le d b.2

theorem initial (a : A.Ordinary) : R.val₀=P := by
  by_contra bad
  have e : v (A.F v (ξ^2) y) ≤ v ξ^2 := by
    apply compare_of_abs u.r (u.cubic_F a)
    have k := u.h.le (A.k_fixed 1)
    exact noAmplify (by bnd u.h) (map_pow _ _ _).le
  have f := R.F_error u.h u.tiny u.s.le
  have p : v (R.F v (ξ^2) y-P)=1 :=
    same (by rw [sub_sub_sub_cancel_right]; exact f.trans_lt u.tiny)
      (u.h.fixed (B.sub_mem R.val_fixed u.fixed) (sub_ne_zero.mpr bad))
  rw [u.F_eq,p,mul_one] at e
  exact ((by simpa only [pow_one] using lower u.r u.pos (by decide : 1<2) :
    v ξ^2 < v ξ).not_ge e)

theorem k₁ (a : A.Ordinary) : A.k 1=0 := by
  have d : v (A.F v (ξ^2) y) ≤ v ξ^3 := by
    have r := R.F_error u.h u.tiny u.s.le
    rw [u.initial a,map_pow] at r
    rw [u.F_eq,pow_succ' (v ξ) 2]
    exact mul_le_mul_right r _
  have e := no_lead (n:=2) u.r u.pos _ (fun k =>
    u.h.fixed (B.mul_mem (A.k_fixed 1) (B.div_mem (ofNat_mem B 3) (ofNat_mem B 4))) k)
    (u.cubic_F a) d
  exact (mul_eq_zero.mp e).resolve_right (by norm_num)

end Conflict
end Axis
