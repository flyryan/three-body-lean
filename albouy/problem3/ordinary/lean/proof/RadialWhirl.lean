import RadialSpin

/-! Add a common instantaneous angular velocity. This need not be
a symmetry of the Newtonian flow. It leaves the six readings unchanged. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial

variable (m : Data) (a : V Phase)
def mx := sc m.det⁻¹ • (m.c22 • Xcol+m.c12 • Ycol)
def my := sc m.det⁻¹ • (m.c12 • Xcol+m.c11 • Ycol)
def whirl := m.impulse (a ×₃ mx m) (a ×₃ my m)

lemma whirl_law : Law (whirl m a) := m.impulse_law _ _

lemma whirl_x : whirl m a ∘ edgeV .x=a ×₃ Xcol := by
  rw [whirl,m.impulse_ve1,←cross_scaled,←cross_scaled,←cross_diff]
  congr 1
  funext i
  simp only [mx,my,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination Xcol i*m.det_unit

lemma whirl_y : whirl m a ∘ edgeV .y=a ×₃ Ycol := by
  rw [whirl,m.impulse_ve2,←cross_scaled,←cross_scaled,←cross_diff]
  congr 1
  funext i
  simp only [mx,my,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination Ycol i*m.det_unit

lemma whirl_rate (e) : whirl m a (rate e)=0 := by
  have t : whirl m a ∘ edgeV e=a ×₃ edgeP e := by
    cases e
    · exact whirl_x m a
    · exact whirl_y m a
    rw [zcol,zvel,dif_add (whirl_law _ _),whirl_x,whirl_y,cross_sum]
  have j : whirl m a ∘ edgeP e=0 := m.fixed_col _ _ _
  rw [rate,dif_dot (whirl_law _ _),t,j,zero_dot,zero_add,dot_comm,cross_dot_r]

lemma whirl_hold (g) : whirl m a (eval₂Hom sc all g)=0 := by
  apply Three.Radial.fixed (whirl_law _ _) (m.impulse_const _ _) _ g
  apply Still.more _ (whirl_rate m a _)
  apply Still.more _ (whirl_rate m a _)
  apply Still.more _ (whirl_rate m a _)
  intro e
  have j : whirl m a ∘ edgeP e=0 := m.fixed_col _ _ _
  rw [side,dif_sq (whirl_law _ _),j,dot_zero,mul_zero]

lemma whirl_S (r) : whirl m a (m.S-sc r)=
    2*(m.L ⋆₃ (Xcol ×₃ (a ×₃ mx m)+Ycol ×₃ (a ×₃ my m))) := by
  have t : whirl m a ∘ m.L=Xcol ×₃ (a ×₃ mx m)+Ycol ×₃ (a ×₃ my m) :=
    funext (m.impulse_L _ _)
  rw [(whirl_law _ _).sub,show whirl m a (sc r)=0 from m.impulse_const _ _ _,
    sub_zero,S,dif_sq (whirl_law _ _),t]

lemma whirl_H (h) : whirl m a (m.H-sc h)=m.L ⋆₃ a := by
  rw [whirl,m.impulse_H,dot_comm (edgeV .x),dot_comm (edgeV .y),cycle_dot,cycle_dot a]
  change _=(Xcol ×₃ (sc m.det⁻¹ • (m.c22 • edgeV .x+m.c12 • edgeV .y))+
    Ycol ×₃ (sc m.det⁻¹ • (m.c12 • edgeV .x+m.c11 • edgeV .y))) ⋆₃ a
  simp only [mx,my,scaled_cross,cross_scaled,add_dot,mul_dot,sum_cross,cross_sum]
  ring

end
end Three.RealPhase.Data.Radial
