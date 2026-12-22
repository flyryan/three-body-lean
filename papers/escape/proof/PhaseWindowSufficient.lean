import PhaseWindowNecessary

/-! All three bounds are sharp. The witnesses allow a zero altitude. -/
namespace Three.PhaseWindow
noncomputable section
open PhasePrice PhaseSpectrum 
variable {a b c d J x y k h A R δ u v : ℝ}

theorem sufficient (a : 0<c) (b : 0<d) (q : 0<δ) (g : Lower c d J h δ) :
    ∃ x y : ℝ, Fits c d J h x y ∧ level c d h x y=h-2*δ := by
  rcases g with f|f|f
  · have n:=div_pos q a
    have u:c*(δ/c)=δ:=mul_div_cancel₀ _ a.ne'
    refine ⟨-(δ/c),δ/c,⟨(neg_lt_zero.mpr n).ne,n.ne',by rw [abs_neg],?_⟩,?_⟩
    · rw [neg_sq,mul_neg,u,←sub_eq_add_neg]
      exact f
    rw [level,abs_neg,abs_of_pos n,mul_neg,u]
    ring
  · have n:=div_pos q b
    have t:δ/d≤peak c J (δ/d):=le_max_left _ _
    have p:=n.trans_le t
    have u:d*(δ/d)=δ:=mul_div_cancel₀ _ b.ne'
    refine ⟨peak c J (δ/d),-(δ/d),⟨p.ne',(neg_lt_zero.mpr n).ne,?_,?_⟩,?_⟩
    · rw [abs_neg,abs_of_pos n,abs_of_pos p]
      exact t
    · rw [mul_neg,u]
      linarith only [f]
    rw [level,abs_neg,abs_of_pos p,abs_of_pos n,mul_neg,u]
    ring
  have n:=div_pos q (add_pos a b)
  let v:=δ/(c+d)
  have z:-v≠0:=(neg_lt_zero.mpr n).ne
  have u:(c+d)*v=δ:=mul_div_cancel₀ _ (add_pos a b).ne'
  refine ⟨-v,-v,⟨z,z,le_rfl,?_⟩,?_⟩
  · rw [neg_sq]
    change J*v^2≤h-δ at f
    linarith only [u,f]
  rw [level,abs_neg,abs_of_pos (show 0<v from n)]
  linarith only [u]

end
end Three.PhaseWindow
