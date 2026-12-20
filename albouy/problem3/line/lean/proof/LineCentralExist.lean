import LineCentralInteger

/-! Find a physical Euler root by compactifying the gap ratio to a unit interval. -/
namespace Three.LineCentral
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c t : ℝ} {w : ℚ}
  {U V : K} {F X A : Fin (n+1) → E} {k : ℝ →+* K}


def compact (a b c y : ℝ) : ℝ :=
  (a+b)*y^5+(3*a+2*b)*y^4*(1-y)+(3*a+b)*y^3*(1-y)^2-
    (b+3*c)*y^2*(1-y)^3-(2*b+3*c)*y*(1-y)^4-(b+c)*(1-y)^5

theorem exists_positive (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ t, Root a b c t := by
  have v : Continuous (compact a b c) := by unfold compact; fun_prop
  have h : compact a b c 0 < 0 := by simp [compact]; linarith
  have l : 0 < compact a b c 1 := by simp [compact]; linarith
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc zero_le_one v.continuousOn
    (show (0:ℝ)∈Set.Icc _ _ from ⟨h.le,l.le⟩)
  have y0 := lt_of_le_of_ne hy.1 (by intro r; rw [←r] at e; exact h.ne e)
  have y1 := lt_of_le_of_ne hy.2 (by intro r; rw [r] at e; exact l.ne' e)
  have z := sub_pos.mpr y1
  let t := y/(1-y)
  have u : 0<t := div_pos y0 z
  refine ⟨t,ha,hb,hc,u,?_⟩
  have p : quintic a b c t = compact a b c y/(1-y)^5 := by
    unfold quintic compact t
    field_simp
  rw [e,zero_div] at p
  have d : quintic a b c t = t^2*(1+t)^2*turn a b c t := by
    unfold quintic turn LineBalance.second LineBalance.first Δ
    field_simp
    ring
  rw [d] at p
  exact (mul_eq_zero.mp p).resolve_left (by positivity)

end
end Three.LineCentral
