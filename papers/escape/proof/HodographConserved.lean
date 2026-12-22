import HodographMotion

/-! Energy and the unnormalized eccentricity vector are constant. -/
namespace Three.Hodograph
noncomputable section
open RealPhase RealPhase.Data RealPhase.Fibre Umbilic Place
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {N U H n v : V E} {R k s : E}


namespace Motion
variable [CharZero E] (a : Motion D k R N U H)
include a

theorem kept_energy : D (energy k R U)=0 := by
  have two : D 2=0 := by rw [←one_add_one_eq_two,a.law.add,a.law.one,add_zero]
  rw [energy,a.law.sub,dif_dot a.law,a.force,mul_dot,dot_mul,dot_comm U,
    div_eq_mul_inv (2*k),prodD a.law,prodD a.law,two,a.parameter,
    LineResidue.inv a.law a.size,a.radial]
  field_simp [a.size]
  ring

lemma rotation : N ×₃ H= -(R^2 • (D ∘ N)) := by
  rw [a.spin,double_cross,←a.radial,dot_mul,a.unit,mul_one]
  have e := congrArg (fun y => R • y) a.divided
  change R • (D R • N + R • (D ∘ N))=R • U at e
  rw [←e]
  simp only [smul_add,smul_smul,sq,mul_comm (D R)]
  abel

theorem kept_vector : D ∘ eccentric k N U H=0 := by
  rw [eccentric,dif_sub a.law,dif_cross a.law,dif_smul a.law,
    a.force,a.constant,cross_zero,add_zero,scaled_cross,a.rotation,a.parameter,
    zero_smul,zero_add,smul_neg,smul_smul,div_mul_cancel₀ _ (pow_ne_zero 2 a.size),
    neg_smul,neg_neg,sub_self]

end Motion

end
end Three.Hodograph
