module

public import Harbor.Mechanical
public import Harbor.Ramp

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
lemma radial_budget (X : V ℝ) (r e : ℝ) (k : 0<c) (u : 0<r) (h : 1≤t) (l : r≤t)
    (p : X ⬝ᵥ X - 2*c/r=e) :
    r * len X ≤ t*(1+2*c)*(1+|e|) := by
  have b : r*len X^2=r*e+2*c := by
    rw [len_sq,←p]
    field_simp
    ring
  have i : len X ≤ 1+len X^2 := by nlinarith [sq_nonneg (len X-1)]
  calc
    _ ≤ r*(1+len X^2) := by gcongr
    _ = r+r*e+2*c := by linarith
    _ ≤ t+t*|e|+2*c*t := by
      have he:=mul_le_mul_of_nonneg_left (le_abs_self e) u.le
      have g:=mul_le_mul_of_nonneg_right l (abs_nonneg e)
      nlinarith [mul_le_mul_of_nonneg_left h k.le]
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ c*t by positivity) (abs_nonneg e)]

lemma Duo.power (p : Duo c z w g f) :
    ∃ M:ℝ, 0<M ∧ ∀ᶠ t in atTop,
      |2*(w t ⬝ᵥ f t)| ≤ M*(1+|energy w (radius z) c t|)/t^2 := by
  obtain ⟨K,k,l⟩:=p.tide
  have m:=p.mass
  refine ⟨6*K*(1+2*c),by positivity,?_⟩
  filter_upwards [p.positive,l] with t h q
  obtain ⟨a,b,d⟩:=h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have t₀ : 0<t := by linarith
  calc
    _ ≤ 2*(3*len (w t)*(K*radius z t/t^3)) := by
      have e:=len_ge (w t)
      exact mul_le_mul_of_nonneg_left ((dot_bound _ _).trans (by gcongr)) (by norm_num)
    _ = 6*K*(radius z t*len (w t))/t^3 := by ring
    _ ≤ 6*K*(t*(1+2*c)*(1+|energy w (radius z) c t|))/t^3 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (radial_budget (w t) _ _ m a b d rfl) (by positivity))
        (by positivity)
    _ = _ := by field_simp

end Harbor
