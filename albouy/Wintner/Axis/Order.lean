module

public import Axis.RadialTerms

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


theorem next_small {n : ℕ} (l : r<1) (p : 0<r) : r^(n+1)<r^n :=
  lower l p (Nat.lt_succ_self n)

theorem lead_term {n : ℕ} (p : 0<v y) (l : v y<1) (w : v z=1)
    (e : v (x-z*y^n) ≤ v y^(n+1)) : v x = v y^n := by
  have b : v (z*y^n)=v y^n := by rw [map_mul,w,one_mul,map_pow]
  exact (same_of_error e ((next_small l p).trans_eq b.symm)).trans b

theorem lead_term₂ {n : ℕ} (p : 0<v y) (l : v y<1) (w : v z=1) (q : v t ≤ 1)
    (e : v (x-(z*y^n+t*y^(n+1))) ≤ v y^(n+2)) : v x = v y^n := by
  apply lead_term p l w
  apply err_trans (e.trans (weaker l.le (Nat.le_succ _)))
  rw [add_sub_cancel_left]
  exact noAmplify q (map_pow _ _ _).le

theorem exact_quot [CharZero E] (h : Zone v B) (m n : ℕ) [Nat.AtLeastTwo m]
    [Nat.AtLeastTwo n] : v ((OfNat.ofNat m:E)/OfNat.ofNat n)=1 := by
  rw [map_div₀,h.number m,h.number n,div_one]

namespace Conflict
variable [IsAlgClosed E] [CharZero E]
variable (u : Conflict v A R ξ y P)
include u

theorem double (a : A.Radial) (p : 0<v y) (n : A.m 2 ≠ 0) :
    v (A.G v (ξ^2) y) = v y ∧
    v (A.F v (ξ^2) y-y*A.G v (ξ^2) y) = v y^2 := by
  have w := u.h.fixed (A.m_fixed 2) n
  have q := u.h.le (A.m_fixed 3)
  have f := F₂_error u.h u.tiny
  have g := G₁_error u.h u.tiny
  have f' := F₃_error u.h u.tiny
  have g' := G₂_error u.h u.tiny
  constructor
  · have x : v (A.m 2*G₁ v (ξ^2))=1 := by
      rw [map_mul,w,g.sameValue u.tiny (exact_quot u.h 3 4),one_mul]
    simpa only [pow_one] using lead_term₂ (n:=1) p u.s x (boundedMul q g'.left)
      (by simpa only [pow_one] using u.radial_G a)
  · have x : v (A.m 2*(F₂ v (ξ^2)-G₁ v (ξ^2)))=1 := by
      rw [map_mul,w,one_mul]
      apply (f.sub g).sameValue u.tiny
      rw [show (3/8-3/4:E)=-(3/8) by ring,v.map_neg]
      exact exact_quot u.h 3 8
    exact lead_term₂ (n:=2) p u.s x (boundedMul q (v.map_sub_le f'.left g'.left)) (u.radial_FG a)

theorem triple (a : A.Radial) (p : 0<v y) (m : A.m 2 = 0) (n : A.m 3 ≠ 0) :
    v (A.G v (ξ^2) y) = v y^2 ∧
    v (A.F v (ξ^2) y-y*A.G v (ξ^2) y) = v y^3 := by
  have w := u.h.fixed (A.m_fixed 3) n
  have f := F₃_error u.h u.tiny
  have g := G₂_error u.h u.tiny
  constructor
  · have x : v (A.m 3*G₂ v (ξ^2))=1 := by
      rw [map_mul,w,one_mul]
      apply g.sameValue u.tiny
      rw [neg_div,v.map_neg]; exact exact_quot u.h 15 16
    exact lead_term (n:=2) p u.s x (by simpa only [m,zero_mul,zero_add] using u.radial_G a)
  · have x : v (A.m 3*(F₃ v (ξ^2)-G₂ v (ξ^2)))=1 := by
      rw [map_mul,w,one_mul]
      apply (f.sub g).sameValue u.tiny
      rw [show (-5/16- -15/16:E)=5/8 by ring]
      exact exact_quot u.h 5 8
    exact lead_term (n:=3) p u.s x (by simpa only [m,zero_mul,zero_add] using u.radial_FG a)
end Conflict
end Axis
