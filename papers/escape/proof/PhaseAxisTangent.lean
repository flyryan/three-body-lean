import PhaseAxisLaw

/-! A single coordinate with nonzero angular component detects any change of direction at fixed size. -/
namespace Three.PhaseAxis
noncomputable section
open ZPlane LogPole LinePole IsoRatio 
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}


def slip (X U : V E) (x u : E) (i : Fin 3) := u*X i-x*U i

variable (m : Axis F X U x u s)
include m

theorem Axis.detect (i : Fin 3) :
    ((X ×₃ U) ×₃ X) ⋆₃ unit i= -x*slip X U x u i := by
  rw [cross_double,m.length,m.along,dot_unit,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,slip]
  ring

omit [CharZero E] in
theorem Axis.choose (h : X ×₃ U≠0) : ∃ i,slip X U x u i≠0 := by
  by_contra! k
  have a : x • U=u • X:=by
    funext i
    exact (sub_eq_zero.mp (k i)).symm
  apply h
  apply (smul_eq_zero.mp _).resolve_left m.nx
  rw [←cross_scaled,a,cross_scaled,cross_self,smul_zero]

theorem Axis.fix (j : slip X U x u i≠0) (l : Law W) (f : ∀ t,F t=0 → W t=0)
    (w : W x=0) (h : W (X i)=0) : W ∘ X=0 := by
  apply perp_zero ((m.detect i).trans_ne (mul_ne_zero (neg_ne_zero.mpr m.nx) j))
  · have p : W ∘ (X ×₃ U)=0:=funext fun k=>f _ (congrFun m.cross k)
    have t:=congrArg W (cross_dot_l X U)
    rwa [dif_dot l,p,zero_dot,zero_add,l.zero] at t
  · have t:=congrArg W m.length
    rw [dif_sq l,powerD l,w,mul_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (two_ne_zero (α:=E))
  rw [unit_dot]
  exact h

theorem Axis.hold (l : Law W) (w : W x=0) (h : W ∘ X=0) (k : W ∘ U=0) :
    W u=0 := by
  have t:=congrArg W m.along
  rw [dif_dot l,h,k,zero_dot,dot_zero,zero_add,prodD l,w,zero_mul] at t
  exact (mul_eq_zero.mp (by simpa using t.symm : x*W u=0)).resolve_left m.nx

end
end Three.PhaseAxis
