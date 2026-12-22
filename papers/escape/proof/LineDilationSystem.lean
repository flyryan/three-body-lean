import LineDilationScale

/-! The rescaled kinetic equations on the same zero-energy shell -/
namespace Three.LineDilation
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {L : Type*} [Field L] [CharZero L] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


omit [CharZero L] in
lemma unchanged (l : L) (e : l ≠ 0) : (p/l)/(q/l) = p/q := by
  rw [div_div_div_cancel_right₀ e]

omit [CharZero L] in
lemma scale (h : Laws j x z p q F 0 A B R) (k : F l = 0) (e : l ≠ 0) :
    Laws j (l^2*x) (l^2*z) (p/l) (q/l) (rescale l F) 0 A B R := by
  refine ⟨h.law.scale _,fun c => ?_,length h.law k e h.xdot,length h.law k e h.zdot,?_,?_,?_⟩
  · rw [rescale,h.fixed,mul_zero]
  · have a := h.energy
    rw [map_zero] at a
    rw [div_mul_div_comm,←sq,a,map_zero,(terms j l x z A).1,(terms j l x z B).1,(terms j l x z R).1]
    ring
  · rw [speed h.law k e,h.pdot,(terms j l x z A).2.2,(terms j l x z B).2.2,(terms j l x z R).2.2]
    ring
  rw [speed h.law k e,h.qdot,(terms j l x z A).2.1,(terms j l x z B).2.1,(terms j l x z R).2.1]
  ring

end
end Three.LineDilation
