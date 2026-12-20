module

public import Ferry.Angular

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def unit_turn (z w : ℝ→V ℝ) (t : ℝ) := t • swing z w (radius z) t

lemma related (w : ℝ→V ℝ) (a : 0<radius z t) (b : 0<t) :
    momentum z w t = half (radius z) t • unit_turn z w t := by
  rw [uniform w a,unit_turn,half,smul_smul,div_mul_cancel₀ _ b.ne']

lemma torque (p : Duo c z w g f) (s : Parabolic c z w)
    (k : Tendsto (momentum z w) atTop (𝓝 0)) :
    ∃ K:ℝ,0<K ∧ ∀ᶠ t in atTop,‖momentum z w t‖ ≤ K*half (radius z) t := by
  obtain ⟨K,a,h⟩:=angular p s
  have d (i : Idx) : ∀ᶠ t in atTop,|momentum z w t i| ≤ K*half (radius z) t := by
    have b : ∀ᶠ t in atTop,HasDerivAt (fun t=>momentum z w t i) ((z t ⨯₃ f t) i) t :=
      (derivative_spin p).mono fun _ r=>hasDerivAt_pi.mp r i
    have r : ∀ᶠ t in atTop,|(z t ⨯₃ f t) i|≤ -K * rate z w t :=
      h.mono fun _ r=>(norm_le_pi_norm _ _).trans r
    have hi:=weak b (derivative_half p) (tendsto_pi_nhds.mp k i)
      (half_zero p s) (b:=-K) (r.mono fun _ j=>(le_abs_self _).trans j)
    have lo:=upper b (derivative_half p) (tendsto_pi_nhds.mp k i)
      (half_zero p s) (b:=K) (r.mono fun _ j=>by linarith [(abs_le.mp j).1])
    filter_upwards [hi,lo] with t n m
    exact abs_le.mpr ⟨by linarith,m⟩
  refine ⟨K,a,?_⟩
  filter_upwards [eventually_all.mpr d,p.pos,eventually_gt_atTop (0:ℝ)] with t e j b
  refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i=>?_
  · unfold half; positivity
  · exact e i

lemma capped_swing (p : Duo c z w g f) (s : Parabolic c z w)
    (k : Tendsto (momentum z w) atTop (𝓝 0)) : capped (unit_turn z w) := by
  obtain ⟨K,a,h⟩:=torque p s k
  refine ⟨K,?_⟩
  filter_upwards [h,p.pos,eventually_gt_atTop (0:ℝ)] with t e j b
  have m : 0<half (radius z) t:=by unfold half;positivity
  rw [related w j b,norm_smul,Real.norm_eq_abs,abs_of_pos m,mul_comm K] at e
  exact le_of_mul_le_mul_left e m

end Ferry
