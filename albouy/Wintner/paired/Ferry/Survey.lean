module

public import Ferry.Ratio

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def zoom (t:ℝ) := t / Real.log t
def scaled (x : ℝ→V ℝ) (t:ℝ) := t⁻¹ • x t
def detrend (x y : ℝ→V ℝ) (t:ℝ) := y t - scaled x t
def flux (z : ℝ→V ℝ) (t:ℝ) := t • z t

structure Scope (q : ℝ→Row ι ℝ) (x y z : ℝ→V ℝ) (X A : V ℝ) : Prop extends Survey q x y z X where
  force : Tendsto (fun t=>t^2 • z t) atTop (𝓝 A)

lemma Scope.equation (p : Scope q x y z X A) :
    ∀ᶠ t in atTop, HasDerivAt (fun s=>s • y s - x s) (t • z t) t := by
  filter_upwards [p.law] with t e
  have h:= ((hasDerivAt_id' t).smul e.2).sub e.1
  simp only [one_smul,add_sub_cancel_right] at h
  exact h

lemma Scope.change (p : Scope q x y z X A) :
    Tendsto (fun t=>zoom t • detrend x y t) atTop (𝓝 A) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have d : ∀ᶠ t in atTop,HasDerivAt Real.log t⁻¹ t :=
    (eventually_gt_atTop (0:ℝ)).mono fun t h=>Real.hasDerivAt_log h.ne'
  have k : Tendsto (fun t=> (t • z t) i / t⁻¹) atTop (𝓝 (A i)) := by
    refine (tendsto_pi_nhds.mp p.force i).congr' (Eventually.of_forall fun t=>?_)
    simp only [Pi.smul_apply,smul_eq_mul,div_inv_eq_mul]
    ring
  refine (infinite_ratio (y₀:=fun t=>(t • y t-x t) i)
    (y₁:=fun t=>(t • z t) i) (p.equation.mono fun _ h=>hasDerivAt_pi.mp h i)
    d Real.tendsto_log_atTop ((eventually_gt_atTop (0:ℝ)).mono fun _ h=>inv_pos.mpr h) k).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t e
  simp only [zoom,detrend,scaled,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp

lemma Scope.less (p : Scope q x y z X A) :
    Tendsto (fun t=>zoom t • flux z t) atTop (𝓝 0) := by
  have e:= (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).smul p.force
  rw [zero_smul] at e
  refine e.congr' (Eventually.of_forall fun t=>?_)
  simp only [Function.comp_apply,zoom,flux,smul_smul,div_eq_mul_inv]
  congr 1
  ring

end Ferry
