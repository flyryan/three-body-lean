module

public import LineSeal.Witness

@[expose] public section
namespace LineSeal
noncomputable section


/-! Separate sign statements for an arbitrary real parameter. -/

variable {a b c d u k f j z t : ℝ}

/-- The discriminant has the sign opposite to a real root. -/
lemma concave (hc : 0 < -c) (h : 0 < 4*a*c-b^2)
    (l : 0 ≤ c+b*t+a*t^2) : False := by
  by_cases w : t=0
  · rw [w] at l
    nlinarith only [l,hc]
  have q:=mul_nonpos_of_nonpos_of_nonneg (show c≤0 by linarith) l
  nlinarith only [q,sq_nonneg (2*c+b*t),mul_pos h (sq_pos_of_ne_zero w)]

lemma small_argument (hd : 0<d) (j₁ : 0 < -d*c-u*b)
    (j₂ : 0 < -d^2*c-d*u*b-u^2*a) (hb : 0<b)
    (l : 0 ≤ c+b*t+a*t^2) (h : d*|t| ≤ u) : False := by
  have e : d*t≤u := le_trans (mul_le_mul_of_nonneg_left (le_abs_self t) hd.le) h
  rcases le_total a 0 with an|ap
  · have q := mul_nonpos_of_nonpos_of_nonneg an (sq_nonneg t)
    have r : 0 ≤ d*(c+b*t) := mul_nonneg hd.le (by linarith)
    nlinarith only [j₁,r,mul_le_mul_of_nonneg_left e hb.le]
  have s:=pow_le_pow_left₀ (mul_nonneg hd.le (abs_nonneg t)) h 2
  rw [mul_pow,sq_abs] at s
  have w := mul_nonneg (sq_nonneg d) l
  nlinarith only [w,j₂,mul_le_mul_of_nonneg_left s ap,
    mul_le_mul_of_nonneg_left e (mul_pos hd hb).le]

lemma large_argument (hu : 0<u) (hf : 0 < -f)
    (hj : 0 < j) (hz : 0 < -z)
    (g : 0 < -(u^3*k-d*u^2*f+d^2*u*j-d^3*z))
    (h : u < d*|t|) (p : z+j*t+f*t^2+k*t^3=0) : False := by
  have nt : t≠0 := by
    intro ht
    rw [ht,abs_zero,mul_zero] at h
    exact h.not_ge hu.le
  let v:=u/t
  have e : |v|≤d := by
    rw [show v=u/t from rfl,abs_div,abs_of_pos hu]
    exact (div_le_iff₀ (abs_pos.mpr nt)).mpr h.le
  have r : 0=u^3*k+u^2*f*v+u*j*v^2+z*v^3 := by
    calc
      0 = u^3*(z+j*t+f*t^2+k*t^3)/t^3 := by rw [p,mul_zero,zero_div]
      _ = _ := by dsimp [v];field_simp;ring
  have e₁ := mul_le_mul_of_nonneg_left
    (show -v ≤ d from le_trans (neg_le_abs v) e) (mul_nonneg (sq_nonneg u) hf.le)
  have e₂ := mul_le_mul_of_nonneg_left
    (show v^2 ≤ d^2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) e 2)
    (mul_pos hu hj).le
  have e₃ : -v^3 ≤ d^3 :=
    (neg_le_abs _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg v) e 3)
  nlinarith only [r,g,e₁,e₂,mul_le_mul_of_nonneg_left e₃ hz.le]

end

end LineSeal
