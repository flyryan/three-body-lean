import ImpulseIntegralPrimitive

/-! The sum of the two free-line integrals, including both endpoints. -/
namespace Three.ImpulseIntegral
noncomputable section
open RealPhase Filter Topology ImpulseGeometry Set MeasureTheory
variable {q v : V ℝ} {σ a r : ℝ}

lemma continuous_force (h : v≠0) (b : normal v q≠0) (hs : σ^2=1) (i : Fin 3) :
    Continuous (fun t => F (u q v σ t) i) := by
  have hl : Continuous (fun a => len (z q v σ a)) :=
    continuous_iff_continuousAt.mpr fun a => (radius h b hs a).continuousAt
  have he : Continuous (fun t => len (u q v σ t)) := by
    simp only [← line_eq]
    exact hl.comp (continuous_id.pow 2)
  have hi := he.inv₀ fun t => (length_pos_iff _).mpr (u_ne h b hs t)
  have hw : Continuous (fun t => u q v σ t i) := by
    simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  exact (hi.pow 3).mul hw

lemma start (q v : V ℝ) (hs : σ^2=1) (i : Fin 3) :
    primitive q v σ i 0 = -normal v q i / (len v * (normal v q ⋆₃ normal v q)) := by
  have e : len (z q v σ 0) = len v := by
    simp only [z,zero_smul,mul_zero,add_zero,zero_add,len,mul_dot,dot_mul]
    rw [← mul_assoc,← pow_two,hs,one_mul]
  rw [primitive,e]
  simp only [zero_mul,zero_sub,mul_zero,add_zero,div_eq_mul_inv,mul_inv_rev]
  linear_combination -((len v)⁻¹ * (normal v q i) * (normal v q ⋆₃ normal v q)⁻¹) * hs

def pair (q v : V ℝ) (i : Fin 3) (t : ℝ) :=
  primitive q v 1 i (t^2) + primitive q v (-1) i (t^2)

lemma finish (q v : V ℝ) (i : Fin 3) : pair q v i (1/2) = 0 := by
  have he : 1 + k q v 1 * (1/2)^2 = -1 + k q v (-1) * (1/2)^2 := by
    unfold k; ring
  unfold pair primitive z
  rw [he]
  ring

theorem exact_value (h : v≠0) (b : normal v q≠0) (i : Fin 3) :
    (∫ r in (0:ℝ)..1/2, 2*r*(F (u q v 1 r) i + F (u q v (-1) r) i)) =
      2 * normal v q i / (len v * (normal v q ⋆₃ normal v q)) := by
  have h₁ : (1:ℝ)^2=1 := by norm_num
  have h₂ : (-1:ℝ)^2=1 := by norm_num
  have hd (t : ℝ) : HasDerivAt (pair q v i)
      (2*t*(F (u q v 1 t) i + F (u q v (-1) t) i)) t := by
    rw [mul_add]
    exact (pulled h b h₁ i t).fun_add (pulled h b h₂ i t)
  have hc := ((continuous_const (y:=(2:ℝ))).mul continuous_id').mul
    ((continuous_force h b h₁ i).add (continuous_force h b h₂ i))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _),finish]
  simp only [pair,zero_pow (by decide : (2:ℕ)≠0),
    start q v h₁,start q v h₂]
  ring

end
end Three.ImpulseIntegral
