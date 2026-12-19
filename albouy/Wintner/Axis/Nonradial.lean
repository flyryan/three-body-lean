module

public import Axis.Replace

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


open Finset
theorem combined {a b : E} (e : v a≤1) (d : v b≤1) (n : ℕ) :
    max (max (v (a*t)^n) (v (a*t)*v (b*y))) (v (b*y)^3) ≤
      max (max (v t^n) (v t*v y)) (v y^3) := by
  have u := noAmplify e (le_refl (v t))
  have p := noAmplify d (le_refl (v y))
  exact max_le_max (max_le_max (pow_le_pow_left₀ zero_le u _) (mul_le_mul' u p))
    (pow_le_pow_left₀ zero_le p _)

variable [CharZero E] [IsAlgClosed E]
namespace Conflict
variable (u : Conflict v A R ξ y P)
include u
set_option maxHeartbeats 700000 in
theorem nearF :
    v (A.F v (ξ^2) y -
        (A.k 1*(3/4)*ξ^2+A.k 2*(-5/32)*ξ^4+A.m 2*(3/8)*y^2)) ≤
      max (max (v ξ^6) (v ξ^2*v y)) (v y^3) := by
  have d :
      v (A.F v (ξ^2) y -
        (A.m 0 + A.k 1*(3/4)*ξ^2+A.k 2*(-5/32)*ξ^4+A.m 1*(-1/2)*y+A.m 2*(3/8)*y^2)) ≤
      max (max (v (ξ^2)^3) (v (ξ^2)*v y)) (v y^3) := by
    unfold Cluster.F Cluster.k Cluster.m
    simp only [sum_mul,←sum_add_distrib,pow_one,pow_zero]
    apply errors
    intro i hi
    have a := u.h.le (A.ha i hi)
    have p := u.h.le (A.hp i hi)
    have k := noAmplify (u.h.le (A.hw i hi)) ((F_near u.h (mulLittle a u.tiny)
      (mulLittle p u.s)).trans (combined a p 3))
    convert k using 2
    ring
  rw [u.zeroth,u.first,zero_mul,zero_mul,zero_add,add_zero,map_pow,←pow_mul] at d
  exact d

set_option maxHeartbeats 500000 in
theorem nearG (a : A.Ordinary) :
    v (A.G v (ξ^2) y-(A.m 2*(3/4)*y + A.m 3*(-15/16)*y^2)) ≤
      max (max (v ξ^4) (v ξ^2*v y)) (v y^3) := by
  have d :
      v (A.G v (ξ^2) y-
        (A.m 1*(-1/2) + A.m 0*(3/8)*ξ^2+A.m 2*(3/4)*y+A.m 3*(-15/16)*y^2)) ≤
      max (max (v (ξ^2)^2) (v (ξ^2)*v y)) (v y^3) := by
    unfold Cluster.G Cluster.m
    simp only [sum_mul,←sum_add_distrib,pow_one,pow_zero]
    apply errors
    intro i hi
    have d := u.h.le (A.ha i hi)
    have p := u.h.le (A.hp i hi)
    have k := noAmplify (boundedMul (u.h.le (A.hw i hi)) p) ((G_near u.h (mulLittle d u.tiny)
      (mulLittle p u.s)).trans (combined d p 2))
    convert k using 2
    linear_combination (A.w i * (3/8) * ξ^2) * a i hi
  rw [u.zeroth,u.first,zero_mul,zero_mul,zero_mul,zero_add,zero_add,map_pow,←pow_mul] at d
  exact d
end Conflict
end Axis
