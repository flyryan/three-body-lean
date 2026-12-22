import PhaseCircleRange

/-! The time derivative scaled by the velocity parameter has the required even and linear forms. -/
namespace Three.PhaseCircle
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic LineChart PhaseField
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z p q r : E}


omit [CharZero E] in
theorem action (b : PhaseBase.Basis F x y u v D W)
    (k : F I=0) (h : r∈base F x y) :
    up I (D r) (W r)∈base F x y ∧ down I (D r) (W r)∈base F x y :=
  ⟨(base F x y).add_mem (b.dm h) ((base F x y).mul_mem (constant x y k) (b.wm h)),
   (base F x y).sub_mem (b.dm h) ((base F x y).mul_mem (constant x y k) (b.wm h))⟩

theorem chart (m : Orbit F x y u v d α β γ P Q)
    (b : PhaseBase.Basis F x y u v D W) (i : I^2= -1)
    (k : F I=0) (n : u^2+v^2≠0) (t : LineFlex.Flex F x y u v) :
    ∃ j, Flow (base F x y).subtype j (vel I u v) (fun z=>vel I u v*F z) := by
  obtain ⟨j,a,d⟩:=LineChart.embed (free m i k n t)
  refine ⟨j,⟨a,d⟩,m.law.scale _,?_,⟨⟨_,flux_mem m k⟩,mul_comm _ _⟩⟩
  intro r
  obtain ⟨f,g⟩:=action b k r.property
  exact ⟨⟨_,(base F x y).mul_mem (size_mem m) f⟩,⟨_,g⟩,track b i _⟩

end
end Three.PhaseCircle
