module

public import Ferry.Eigen

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def direction (z : ℝ→V ℝ) := ray z (radius z)

def twist (z w : ℝ→V ℝ) (t : ℝ) :=
  (step (radius z) t)⁻¹ • (unit_turn z w t ⨯₃ direction z t)

lemma jerk (Z U : V ℝ) {r : ℝ} (b : r^2=Z ⬝ᵥ Z) (h : 0<r) (k : 0<t) :
    (t^2)⁻¹ • ((r*√r/t)⁻¹ • ((t • ((r⁻¹ • Z) ⨯₃ (√r • U))) ⨯₃ (r⁻¹ • Z))) =
    r⁻¹ • U + (-(Z ⬝ᵥ U/r) /r^2) • Z := by
  simp only [map_smul,LinearMap.smul_apply,smul_smul,cross_cross_eq_smul_sub_smul,←b,
    dotProduct_comm U Z]
  ext i
  have e:=Real.sqrt_pos.mpr h
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  ring

lemma heading (p : Duo c z w g f) : ∀ᶠ t in atTop,HasDerivAt (direction z)
    ((t^2)⁻¹ • twist z w t) t := by
  filter_upwards [p.rad,p.law,p.pos,eventually_gt_atTop (0:ℝ)] with t a b d h
  rw [twist,unit_turn,swing,direction,ray,drift,step,jerk _ _ (radius_sq z t) d h]
  exact (a.inv d.ne').smul b.1

lemma cap_cross (hx : capped x) (hy : capped y) :
    capped (fun t=>x t ⨯₃ y t) := by
  obtain ⟨a,h⟩:=hx
  obtain ⟨b,k⟩:=hy
  refine ⟨3*a*(3*b),?_⟩
  filter_upwards [h,k] with t p q
  apply (cross_bound _ _).trans
  exact mul_le_mul ((len_upper _).trans (by gcongr)) (by gcongr)
    (by positivity) (mul_nonneg (by norm_num) ((norm_nonneg _).trans p))

end Ferry
