import LineDilationSystem

/-! Time and length supply independent variations for a changing shape -/
namespace Three.LineDilation
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {L : Type*} [Field L] [CharZero L] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


omit [CharZero L] in
lemma free (d : Law F) (e : Law U) (f : ∀ c, F (j c) = 0) (g : ∀ c, U (j c) = 0)
    (m : F z ≠ 0) (k : F x*U z-F z*U x ≠ 0) : LineChart.Free j x z := by
  have t : Law (fun y => U z*F y - F z*U y) :=
    (d.scale (U z)).minus (e.scale (F z))
  refine ⟨_,_,t,d,fun c => ?_,f,?_,?_,m⟩
  · rw [f,g,mul_zero,mul_zero,sub_zero]
  · rwa [mul_comm (U z)]
  ring

structure Factor (j : ℂ →+* L) (x z l : L) (F U : L → L) : Prop where
  law : Law U
  ldot : U l = 1
  rigid : F l = 0
  base : ∀ c, U (j c) = 0
  left : U x = 0
  right : U z = 0

omit [CharZero L] in
lemma Factor.ne (a : Factor j x z l F U) : l ≠ 0 :=
  fun k => zero_ne_one (a.law.zero.symm.trans (k ▸ a.ldot))

lemma rank (h : Laws j x z p q F b A B R) (c : Factor j x z l F U) (n : q ≠ 0)
    (k : p*z-q*x ≠ 0) : LineChart.Free j (l^2*x) (l^2*z) := by
  have w : (2:L) ≠ 0 := by norm_num
  refine free h.law c.law h.fixed c.base ?_ ?_
  · rw [prodD h.law,powerD h.law,c.rigid,h.zdot,mul_zero,zero_mul,zero_add]
    exact mul_ne_zero (pow_ne_zero _ c.ne) (mul_ne_zero w n)
  convert mul_ne_zero (mul_ne_zero (by norm_num : (4:L) ≠ 0) (pow_ne_zero 3 c.ne)) k using 1
  rw [prodD h.law,prodD h.law,prodD c.law,prodD c.law,powerD h.law,powerD c.law,
    c.rigid,c.ldot,h.xdot,h.zdot,c.left,c.right]
  ring

end
end Three.LineDilation
