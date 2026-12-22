import PhaseWindowInverse

/-! Three different nonpositive sign patterns impose the three scalar bounds. -/
namespace Three.PhaseWindow
noncomputable section
open PhasePrice PhaseSpectrum 
variable {a b c d J x y k h A R δ u v : ℝ}

theorem necessary (a : 0<c) (b : 0<d) (j : 0<J) (q : 0<δ)
    (g : Fits c d J h x y) (u : level c d h x y=h-2*δ) :
    Lower c d J h δ := by
  obtain ⟨n,m,v,e⟩:=g
  unfold level at u
  rcases n.lt_or_gt with nx|px <;> rcases m.lt_or_gt with ny|py
  · rw [abs_of_neg nx,abs_of_neg ny] at u v
    have k:δ= -c*x-d*y:=by linarith only [u]
    have z:δ/(c+d)≤ -x:=(div_le_iff₀ (add_pos a b)).mpr (by
      linarith only [k,mul_le_mul_of_nonneg_left v b.le])
    have w:=pow_le_pow_left₀ (div_pos q (add_pos a b)).le z 2
    rw [neg_sq] at w
    exact .inr (.inr (by linarith only [e,k,mul_le_mul_of_nonneg_left w j.le]))
  · rw [abs_of_neg nx,abs_of_pos py] at u v
    have z:δ/c= -x:=(div_eq_iff a.ne').mpr (by linarith only [u])
    left
    rw [z,neg_sq]
    linarith only [e,u,mul_le_mul_of_nonneg_left v b.le]
  · rw [abs_of_pos px,abs_of_neg ny] at u v
    have z:δ/d= -y:=(div_eq_iff b.ne').mpr (by linarith only [u])
    right
    left
    rw [z]
    linarith only [u,e,optimal (c:=c) j v]
  rw [abs_of_pos px,abs_of_pos py] at u
  exfalso
  linarith only [q,u]

end
end Three.PhaseWindow
