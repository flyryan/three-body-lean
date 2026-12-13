module

public import ThreeBody.SpatialLimited

/-! # Completeness of the exact rotation test in space -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

noncomputable def axis (i : Fin 3) : E := EuclideanSpace.single i 1

lemma resolution (x : E) : x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
  ext i
  fin_cases i <;> norm_num [axis]

variable {M : Masses} {X V : Triple3}

lemma add_first (x y z : E) :
    M.angular X V (x+y) z = M.angular X V x z + M.angular X V y z := by
  simp only [Masses.angular,Masses.relative,components,inner_add_right,Real.inner_apply]
  ring

lemma scale_first (s : ℝ) (x z : E) :
    M.angular X V (s • x) z = s * M.angular X V x z := by
  simp only [Masses.angular,Masses.relative,components,real_inner_smul_right,Real.inner_apply]
  ring

lemma swap (x z : E) : M.angular X V z x = -M.angular X V x z := by
  simp only [Masses.angular,Masses.relative,components,Real.inner_apply]
  ring

lemma first_zero {y : E} (h : ∀ i, M.angular X V (axis i) y = 0) (x : E) :
    M.angular X V x y = 0 := by
  rw [resolution x]
  simp only [add_first,scale_first,h,mul_zero,add_zero]

theorem zero_on_axes (h : ∀ i j, M.angular X V (axis i) (axis j) = 0) (x y : E) :
    M.angular X V x y = 0 := by
  rw [swap]
  have hx (i : Fin 3) : M.angular X V (axis i) x = 0 := by
    rw [swap,first_zero (fun j => h j i),neg_zero]
  rw [first_zero hx,neg_zero]

theorem Problem.spin_iff (d : Problem) (h : d.Valid) :
    d.spin h = true ↔ (d.system h).Rotating (fromTrio d.X) (fromTrio d.V) := by
  refine ⟨d.spin_ok h,?_⟩
  rw [System.Rotating,fromTrio_ok,fromTrio_ok,Problem.parameters_ok]
  rintro ⟨x,y,hn⟩
  rw [Problem.spin,Exact.Parameters.hasSpin,decide_eq_true_eq]
  by_contra! hz
  apply hn
  apply zero_on_axes
  intro i j
  have hq : ((d.parameters h).spin d.X d.V i j:ℝ) = 0 := by exact_mod_cast hz i j
  rw [Exact.Parameters.spin_cast] at hq
  exact hq

end ThreeBody.Space.Enclosures
