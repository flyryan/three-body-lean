import RatioRigidTurn

/-! Newton's three positive masses exclude the remaining rigid scalene balance. -/
namespace Three.RatioRigid
noncomputable section
open Three RatioMotion RatioForces
variable {E : Type} [Field E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E}


lemma diagonal (n : L≠0) (z : s≠0) :
    aa k u v s-dd k u v L s=k*(1/L^3-1)+L*ee u L s-bb v L s/L := by
  unfold aa dd bb ee
  field_simp
  ring

lemma off (n : L≠0) (z : s≠0) (p : bb v L s+ee u L s=0) :
    lead u v L*bb v L s+u*v*(1/L^3-1)=0 := by
  have i : lead u v L*bb v L s+u*v*(1/L^3-1)=v*L*(bb v L s+ee u L s) := by
    unfold lead bb ee
    field_simp
    ring
  rw [i,p,mul_zero]

lemma row (n : L≠0) (z : s≠0) (t : s^2+2*L*c=1+L^2)
    (p : bb v L s+ee u L s=0)
    (h : aa k u v s-dd k u v L s+(bb v L s-ee u L s)*c=0) :
    (L*k*lead u v L+u*v*s^2)*(1/L^3-1)=0 := by
  have i : L*k*(1/L^3-1)-s^2*bb v L s=0 := by
    have j:=div_mul_cancel₀ (bb v L s) n
    rw [diagonal n z] at h
    linear_combination L*h-L*(L-c)*p-bb v L s*t+j
  linear_combination lead u v L*i+s^2*off n z p

lemma impossible [LinearOrder E] [IsStrictOrderedRing E] (hk : 0<k) (hu : 0<u) (hv : 0<v) (hl : 0<L)
    (l : L≠1) (z : s≠0) (t : s^2+2*L*c=1+L^2) (p : bb v L s+ee u L s=0)
    (h : aa k u v s-dd k u v L s+(bb v L s-ee u L s)*c=0) : False := by
  have f:=row hl.ne' z t p h
  have a : 0<L*k*lead u v L+u*v*s^2 := by unfold lead;positivity
  have b:=sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left a.ne')
  have i:= (div_eq_iff (pow_ne_zero 3 hl.ne')).mp b
  have r : (L-1)*(L^2+L+1)=0:=by linear_combination -i
  exact (mul_ne_zero (sub_ne_zero.mpr l) (by positivity)) r

end
end Three.RatioRigid
