import SweepLine

/-! Releasing energy by a radial velocity change preserves the
first derivative of alignment modulo the alignment equations. -/
namespace Three.RealPhase.Data.Line
noncomputable section
open Restriction Symmetry MvPolynomial
variable (m : Data) {P : Ideal Phase} {h : ℝ}

lemma energy_drop (p : P.IsPrime) (a : m.H-sc h∈P) :
    core (m.impulse_law Xcol 0) P<P := by
  let D := m.impulse Xcol 0
  have d : Law D := m.impulse_law _ _
  let z := edgeV .x ⋆₃ Xcol
  have dz : D z=m.c11*(Xcol ⋆₃ Xcol) := by
    rw [show z=_ from rfl,dif_dot d]
    change (m.impulse Xcol 0 ∘ edgeV .x) ⋆₃ Xcol+
      edgeV .x ⋆₃ (m.impulse Xcol 0 ∘ edgeP .x)=_
    rw [m.impulse_ve1,m.fixed_col,smul_zero,sub_zero,dot_zero,add_zero,mul_dot]
  have t : core d P<P := by
    by_cases v : z∈P
    · apply proper_core d v
      rw [dz]
      intro u
      exact x_sq_out p ((p.mem_or_mem u).resolve_left
        (scalar_out p (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₂)).ne'))
    apply proper_core d a
    change m.impulse Xcol 0 (m.H-sc h)∉P
    rw [m.impulse_H,dot_zero,add_zero]
    exact v
  exact t

lemma radial (i) :
    m.impulse Xcol 0 (m.derivative (normalXY i))=m.c11*normalXY i := by
  have k : m.impulse Xcol 0 ∘ (m.derivative ∘ normalXY)=m.c11 • normalXY := by
    rw [normalXY,Xcol,Ycol,dif_cross m.law,m.dpos,m.dpos,dif_add (m.impulse_law _ _),
      dif_cross (m.impulse_law _ _),dif_cross (m.impulse_law _ _),m.fixed_col,m.fixed_col,
      m.impulse_ve1,m.impulse_ve2,cross_zero,zero_cross,add_zero,zero_add,
      smul_zero,sub_zero,smul_zero,scaled_cross,cross_diff,cross_zero,cross_scaled]
    change _+ (0 - _ • (Xcol ×₃ Xcol))=_
    rw [cross_self,smul_zero,sub_zero,add_zero]
  exact congrFun k i

lemma preserve_normal (d : m.Invariant P) (v : ∀ i, normalXY i∈P) (i) :
    m.derivative (normalXY i)∈core (m.impulse_law Xcol 0) P := by
  apply core_once _ (d _ (v i))
  · rw [radial];exact P.mul_mem_left _ (v i)
  · rw [←elem_normal]
    exact second_B fixed_x fixed_zero _ _ _

end
end Three.RealPhase.Data.Line
