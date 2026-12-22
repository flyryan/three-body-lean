import RateFibreWork

/-! The exact energy change along a momentum chord and positivity of its quadratic coefficient. -/
namespace Three.RateFibre
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot}


variable {z : PairV}

def step (m : Data) (u : Triple) (z : PairV) (t : ℝ) : Triple :=
  let w := m.launchV z.1 z.2
  ⟨u.a+t • w.a,u.b+t • w.b,u.c+t • w.c⟩

lemma positive (m : Data) (h : z≠0) : 0<m.cost z.1 z.2 := by
  have e : m.cost z.1 z.2=
      (m.m₁⁻¹*(z.1 ⋆₃ z.1)+m.m₂⁻¹*((z.1-z.2) ⋆₃ (z.1-z.2))+m.m₃⁻¹*(z.2 ⋆₃ z.2))/2 := by
    rw [m.cost_form,sub_dot,dot_sub,dot_sub,dot_comm z.2 z.1];ring
  rw [e]
  apply div_pos _ zero_lt_two
  have k:=mul_nonneg (inv_pos.mpr m.h₂).le (RealPhase.sq_nonneg (z.1-z.2))
  by_cases b : z.1=0
  · have c : z.2≠0 := fun f=>h (Prod.ext b f)
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (inv_pos.mpr m.h₁).le (RealPhase.sq_nonneg _)) k)
      (mul_pos (inv_pos.mpr m.h₃) (norm_positive c))
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr m.h₁) (norm_positive b)) k)
    (mul_nonneg (inv_pos.mpr m.h₃).le (RealPhase.sq_nonneg _))

lemma work (m : Data) (u : Triple) (z : PairV) :
    let w := m.launchV z.1 z.2
    m.m₁*(u.a ⋆₃ w.a)+m.m₂*(u.b ⋆₃ w.b)+m.m₃*(u.c ⋆₃ w.c)=power u z := by
  simp only [launchV,dot_mul,dot_sub,power,sub_dot,←mul_assoc,mul_neg,
    mul_inv_cancel₀ m.h₁.ne',mul_inv_cancel₀ m.h₂.ne',mul_inv_cancel₀ m.h₃.ne']
  ring

lemma kinetic (m : Data) (u : Triple) (z : PairV) (t : ℝ) :
    m.kinetic (step m u z t)=m.kinetic u+t*(power u z+t*m.cost z.1 z.2) := by
  change m.kinetic (ScaleRay.radial t (m.launchV z.1 z.2) u)=_
  rw [ScaleRay.kin_add,←work]
  simp only [ScaleRay.moment,cost,dot_comm _ u.a,dot_comm _ u.b,dot_comm _ u.c]
  ring

lemma compare (m : Data) (u : Triple) {z w : PairV} (e : step m u z t=step m u w s) :
    t • z=s • w := by
  have a := add_left_cancel (show u.a+t • ((-m.m₁⁻¹) • z.1)=
    u.a+s • ((-m.m₁⁻¹) • w.1) from congrArg Triple.a e)
  have c := add_left_cancel (show u.c+t • (m.m₃⁻¹ • z.2)=
    u.c+s • (m.m₃⁻¹ • w.2) from congrArg Triple.c e)
  rw [smul_comm t,smul_comm s] at a c
  exact Prod.ext (smul_right_injective _ (neg_ne_zero.mpr (inv_ne_zero m.h₁.ne')) a)
    (smul_right_injective _ (inv_ne_zero m.h₃.ne') c)

end
end Three.RateFibre
