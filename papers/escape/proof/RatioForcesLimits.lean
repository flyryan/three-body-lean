import RatioForcesValues

/-! Each regularized entry has the stated value at zero. -/
namespace Three.RatioForces
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioMotion
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E} {g : Clock D s}


lemma Parameters.rows (p : Parameters D k u v L) (g : Clock D s) :
    at0 g (s^3*aa k u v s) (-v) ∧ at0 g (s^3*bb v L s) (v*L) ∧
    at0 g (s^3*ee u L s) (u/L) ∧ at0 g (s^3*dd k u v L s) (-u) := by
  have h:= (at0.origin g).pow 3
  have j:=at0.const g p.first
  have t:=at0.const g p.second
  have a:=at0.const g p.ratio
  have u₁:=j.div a p.nz
  have hn:=g.nz
  have ln:=p.nz
  refine ⟨?_,?_,?_,?_⟩
  · convert (h.mul (at0.const g (g.law.neg (k+u) |>.trans
      (by rw [g.law.add,p.common,p.first];ring)))).sub t using 1
    · unfold aa
      field_simp
    · ring
  · convert (t.mul a).sub (h.mul (t.div (a.pow 2) (pow_ne_zero 2 ln))) using 1
    · unfold bb
      field_simp
    · ring
  · convert u₁.sub (h.mul u₁) using 1
    · unfold ee
      field_simp
    · ring
  · have neg:=at0.const g (g.law.neg (k+v) |>.trans (by rw [g.law.add,p.common,p.second];ring))
    convert (h.mul (neg.div (a.pow 3) (pow_ne_zero 3 ln))).sub j using 1
    · unfold dd
      field_simp
    · ring

lemma Parameters.angle (p : Parameters D k u v L) (g : Clock D s)
    (t : s^2+2*L*c=1+L^2) : at0 g c (center L) ∧ at0 g (eta L s) 0 := by
  obtain ⟨o,m,_⟩:=digit g
  have a:=at0.const g p.ratio
  have b:= (at0.origin g).pow 2
  have n:=p.nz
  have step : 2*L≠0:=mul_ne_zero (by norm_num) n
  constructor
  · convert ((o.add (a.pow 2)).sub b).div (m.mul a) step using 1
    · rw [eq_div_iff step]
      linear_combination t
    · rw [center]
      ring
  · convert ((at0.const g g.law.zero).sub b).div a n using 1
    · rw [eta,zero_sub]
    · ring

end
end Three.RatioForces
