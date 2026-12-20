import PlaneHeight

/-! A positive radial impulse on the second momentum can realize
any chosen energy above the energy of the unperturbed launch. -/
namespace Three.RealPhase.Data
noncomputable section

lemma quadratic_increase {a b c : ℝ} (h : 0<a) (k : 0<c) :
    ∃ t : ℝ, 0<t ∧ a*t+b>0 ∧ a*t^2/2+b*t=c := by
  let s := Real.sqrt (b^2+2*a*c)
  have hs : s^2=b^2+2*a*c := Real.sq_sqrt (by positivity)
  have nn : 0≤s := Real.sqrt_nonneg _
  have sa : b<s := by nlinarith [mul_pos h k]
  have sp : 0<s := by nlinarith [mul_pos h k,_root_.sq_nonneg b]
  let t := (s-b)/a
  have atb : a*t+b=s := by rw [show a*t=s-b from mul_div_cancel₀ _ h.ne',sub_add_cancel]
  refine ⟨t,div_pos (sub_pos.mpr sa) h,by rwa [atb],?_⟩
  rw [←atb] at hs
  apply mul_left_cancel₀ (show 2*a≠0 by positivity)
  linear_combination hs

variable (m : Data)
def cost (p q : V ℝ) := m.kinetic (m.launchV p q)
def secondV (p q : V ℝ) := (m.m₂⁻¹+m.m₃⁻¹) • q - m.m₂⁻¹ • p

lemma cost_form (p q : V ℝ) :
    m.cost p q=((m.m₁⁻¹+m.m₂⁻¹)*(p ⋆₃ p)-2*m.m₂⁻¹*(p ⋆₃ q)+
      (m.m₂⁻¹+m.m₃⁻¹)*(q ⋆₃ q))/2 := by
  have i := m.h₁.ne'
  have j := m.h₂.ne'
  have k := m.h₃.ne'
  simp only [cost,kinetic,launchV,mul_dot,dot_mul,sub_dot,dot_sub,dot_comm q p]
  field_simp
  ring

lemma secondV_eq (p q : V ℝ) :
    (m.launchV p q).c-(m.launchV p q).b=m.secondV p q := by
  simp only [launchV,secondV,add_smul,smul_sub]
  abel

lemma radial_cost (p q y : V ℝ) (t : ℝ) :
    m.cost p (q+t • y)=m.cost p q+
    ((m.m₂⁻¹+m.m₃⁻¹)*(y ⋆₃ y)*t^2/2+(m.secondV p q ⋆₃ y)*t) := by
  simp only [m.cost_form,secondV,mul_dot,dot_mul,sub_dot,dot_add,add_dot,dot_comm y q]
  ring
lemma radial_change (p q y : V ℝ) (t : ℝ) :
    m.secondV p (q+t • y) ⋆₃ y=(m.m₂⁻¹+m.m₃⁻¹)*(y ⋆₃ y)*t+(m.secondV p q ⋆₃ y) := by
  simp only [secondV,mul_dot,sub_dot,add_dot]
  ring

lemma choose_second {p q y : V ℝ} {target : ℝ} (n : y≠0) (k : m.cost p q<target) :
    ∃ t : ℝ, 0<t ∧ m.cost p (q+t • y)=target ∧ m.secondV p (q+t • y) ⋆₃ y ≠ 0 := by
  have h := mul_pos (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)) (norm_positive n)
  obtain ⟨t,u,v,w⟩ := quadratic_increase (b:=m.secondV p q ⋆₃ y) h (sub_pos.mpr k)
  exact ⟨t,u,by rw [m.radial_cost,w,add_sub_cancel],by rw [m.radial_change];exact v.ne'⟩
end
end Three.RealPhase.Data
