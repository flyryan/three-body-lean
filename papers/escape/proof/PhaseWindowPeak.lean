import PhaseHalfFinal

/-! Optimize the positive base term on the half-line of eligible inverse base lengths. -/
namespace Three.PhaseWindow
noncomputable section
open PhasePrice PhaseSpectrum 
variable {a b c d J x y k h A R δ u v : ℝ}

def peak (c J y : ℝ) := max y (c/(2*J))

def Lower (c d J h δ : ℝ) :=
  J*(δ/c)^2≤h-δ+d*(δ/c) ∨
  J*(peak c J (δ/d))^2≤h-δ+c*peak c J (δ/d) ∨
  J*(δ/(c+d))^2≤h-δ

lemma optimal (j : 0<J) (q : y≤x) :
    J*peak c J y^2-c*peak c J y ≤ J*x^2-c*x := by
  have p:0<2*J:=mul_pos zero_lt_two j
  rcases le_total y (c/(2*J)) with z|z
  · rw [peak,max_eq_right z]
    have e:=_root_.sq_nonneg (2*J*x-c)
    field_simp
    linarith only [e]
  rw [peak,max_eq_left z]
  have v:0≤J*(x+y)-c:=by
    have i:=(div_le_iff₀ p).mp z
    linarith only [i,mul_nonneg j.le (sub_nonneg.mpr q)]
  linarith only [mul_nonneg (sub_nonneg.mpr q) v]

end
end Three.PhaseWindow
