import PhaseBaseBasic

/-! Position derivatives preserve the common kernel by commutation. -/
namespace Three.PhaseBase
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape LinePolynomial LineChart Polynomial
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {z a r : E}


omit [CharZero E] in
theorem stable (l : Law D) (k : ∀ a,F a=0 → D a=0)
    (a : D x∈base F x y) (b : D y∈base F x y)
    (t : z∈base F x y) : D z∈base F x y := by
  intro W h
  apply sub_eq_zero.mp
  convert t (bracket W D) (show Vertical F x y (bracket W D) from ?_) using 1
  · rw [bracket,t W h,l.zero]
  refine ⟨law_bracket h.1 l,?_,?_,?_⟩
  · intro r e
    rw [bracket,h.2.1 r e,k r e,l.zero,h.1.zero,sub_zero]
  · rw [bracket,h.2.2.1,l.zero,a W h,sub_zero]
  rw [bracket,h.2.2.2,l.zero,b W h,sub_zero]

structure Basis (F : E → E) (x y u v : E) (D W : E → E) : Prop where
  first : Law D
  second : Law W
  cf : ∀ a,F a=0 → D a=0
  cs : ∀ a,F a=0 → W a=0
  dx : D x=1
  dy : D y=0
  wx : W x=0
  wy : W y=1
  chain : ∀ a,F a=u*D a+v*W a

omit [CharZero E] in
theorem Basis.dm (m : Basis F x y u v D W) (t : a∈base F x y) : D a∈base F x y :=
  stable m.first m.cf (by rw [m.dx];exact (base F x y).one_mem)
    (by rw [m.dy];exact (base F x y).zero_mem) t

omit [CharZero E] in
theorem Basis.wm (m : Basis F x y u v D W) (t : a∈base F x y) : W a∈base F x y :=
  stable m.second m.cs (by rw [m.wx];exact (base F x y).zero_mem)
    (by rw [m.wy];exact (base F x y).one_mem) t

end
end Three.PhaseBase
