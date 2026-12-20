module

public import Ferry.Ruler

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
lemma cross_bound (X Y : V ℝ) : ‖X ⨯₃ Y‖≤len X*(3*‖Y‖) := by
  apply (le_len _).trans
  refine le_trans (b:=len X * len Y) ?_ (mul_le_mul_of_nonneg_left (len_upper _) (len_ge _))
  apply le_of_sq_le_sq _ (mul_nonneg (len_ge _) (len_ge _))
  rw [mul_pow,len_sq,len_sq,len_sq,cross_dot_cross,dotProduct_comm Y X]
  exact sub_le_self _ (mul_self_nonneg _)

lemma comparison (K : ℝ) (a : 0<radius z t) (b : 0<t)
    (l : ‖f t‖≤K*radius z t/t^3) :
    ‖z t ⨯₃ f t‖ ≤ 3*K*step (radius z) t * (half (radius z) t/t) := by
  apply (cross_bound _ _).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by norm_num: (0:ℝ)≤3))
    (len_ge _)).trans
  apply le_of_eq
  change radius z t * (3 * (K*radius z t/t^3)) = _
  rw [step,half]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt a.le,mul_comm]

lemma angular (p : Duo c z w g f) (s : Parabolic c z w) :
    ∃ K:ℝ,0<K ∧ ∀ᶠ t in atTop,‖z t ⨯₃ f t‖ ≤ -K * rate z w t := by
  obtain ⟨K,k,h⟩:=p.tide
  have a:=lead_pos p.mass
  refine ⟨6*K*(lead c+1),by positivity,?_⟩
  filter_upwards [p.pos,h,(ratio_limit p s).eventually (ge_mem_nhds (show (2:ℝ)/3<1 by norm_num)),
    (scale_step p s).eventually (ge_mem_nhds (lt_add_one (lead c))),
    eventually_gt_atTop (0:ℝ)] with t r u i j b
  have l:0<half (radius z) t/t:=by unfold half;positivity
  apply (comparison K r b u).trans
  rw [rate]
  nlinarith only [mul_le_mul_of_nonneg_right j (by positivity:0≤K*(half (radius z) t/t)),
    mul_le_mul_of_nonneg_right i (by positivity:0≤K*(lead c+1)*(half (radius z) t/t))]

end Ferry
