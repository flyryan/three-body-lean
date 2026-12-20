module

public import Harbor.Ramp

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {e f₁ : ℝ→ℝ}

lemma square_cap (M x y : ℝ) (p : 0<M)
    (a : |y|≤M*(1+|x|)/t^2) :
    2*x*y ≤ 4*M*(1+x^2)/t^2 := by
  calc
    _ ≤ |2*x*y| := le_abs_self _
    _ ≤ 2*|x| *(M*(1+|x|)/t^2) := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
      gcongr
    _ = (2*|x| *(1+|x|))*M/t^2 := by ring
    _ ≤ _ := by
      rw [mul_right_comm 4 M _]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_abs x,sq_nonneg (|x|-1)]) p.le) (sq_nonneg _)

lemma leash (d : ∀ᶠ t in atTop,HasDerivAt e (f₁ t) t)
    {M : ℝ} (p : 0<M) (a : ∀ᶠ t in atTop,|f₁ t|≤M*(1+|e t|)/t^2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t in atTop, |e t|≤ C := by
  let G (t:ℝ):=(1+8*M/t)*(1+e t^2)
  have h : ∀ᶠ t in atTop,∃ c,HasDerivAt G c t ∧ c≤0 := by
    filter_upwards [d,a,eventually_ge_atTop (8*M)] with t k b u
    have tp : 0<t := lt_of_lt_of_le (by positivity : 0<8*M) u
    have z:=square_cap _ _ _ p b
    have s : HasDerivAt (fun x:ℝ=>1+8*M/x) (-(8*M)/t^2) t := by
      convert (hasDerivAt_const t (8*M)).div (hasDerivAt_id' _) tp.ne' |>.const_add 1 using 1
      ring
    have w : HasDerivAt (fun x=>1+e x^2) (2*e t*f₁ t) t := by
      simpa using (k.pow 2).const_add 1
    refine ⟨_,s.mul w,?_⟩
    have k' : 1+8*M/t≤2 := by linarith [div_le_one_of_le₀ u tp.le]
    have b' := (mul_le_mul_of_nonneg_left z (by positivity:0≤1+8*M/t)).trans
      (mul_le_mul_of_nonneg_right k' (by positivity))
    exact (add_le_add (le_refl _) b').trans (le_of_eq (by ring))
  obtain ⟨s,r,k⟩ := ((decreasing h).and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨G s, show 0<(1+8*M/s)*(1+e s^2) by positivity,?_⟩
  filter_upwards [eventually_ge_atTop s] with t st
  have tp:=k.trans_le st
  apply le_trans _ (r _ st)
  change |e t| ≤ (1+8*M/t)*(1+e t^2)
  nlinarith [sq_abs (e t),sq_nonneg (|e t|-1),
    show 0≤8*M/t*(1+e t^2) by positivity]

end Harbor
