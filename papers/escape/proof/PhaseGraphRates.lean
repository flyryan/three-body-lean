import PhaseGraphChain

/-! The proposed first rate and the energy gradient force the partner rate. -/
namespace Three.PhaseGraph
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z a r p q U V : E}


variable (m : Orbit F x y u v d α β γ P Q)
    (b : PhaseBase.Basis F x y u v D W)
include m b

theorem partner (n : p≠0) (a : p*q=PhaseCircle.size u v)
    (w : travel D W I p q p=vel I (F u) (F v)) :
    travel D W I p q q=bar I (F u) (F v) := by
  have h:=congrArg (travel D W I p q) a
  rw [prodD (rule b _ _ _),w,PhaseCircle.gradient m (rule b _ _ _) (fun _=>kills b _ _ _),
    at_x b,at_y b] at h
  apply mul_left_cancel₀ n
  rw [bar,down]
  rw [vel,up] at h
  linear_combination h

theorem rates (i : I^2= -1) (k : F I=0) (n : p≠0) (a : p*q=PhaseCircle.size u v)
    (w : travel D W I p q p=vel I (F u) (F v)) :
    travel D W I p q (p+q)=F u ∧ travel D W I p q (I*(q-p))=F v := by
  have h:=partner m b n a w
  have l:=rule b I p q
  constructor
  · rw [l.add,w,h,PhaseCircle.first]
  rw [prodD l,kills b _ _ _ k,l.sub,h,w,zero_mul,zero_add,PhaseCircle.second i]

end
end Three.PhaseGraph
