import RatioForcesMatrix

/-! The logarithmic shape clock follows from the law of cosines. -/
namespace Three.RatioForces
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioMotion
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E} {g : Clock D s}


def logD (D : E→E) (c L s : E) := fun z=>eta L s*cosine D c z

omit [CharZero E] in
lemma Parameters.transfer (p : Parameters D k u v L) (s c : E) :
    Parameters (logD D c L s) k u v L := by
  refine ⟨?_,?_,?_,?_,p.nz,p.unequal,p.positive⟩ <;>
    simp only [logD,cosine,p.common,p.first,p.second,p.ratio,mul_zero]

lemma Parameters.axis (p : Parameters D k u v L) (l : Law D)
    (t : s^2+2*L*c=1+L^2) (n : D c≠0) (z : s≠0) :
    Clock (logD D c L s) s := by
  have d := l.scale (D c)⁻¹
  have i : Law (cosine D c):=d
  have j:=congrArg (cosine D c) t
  have u : cosine D c L=0:=by rw [cosine,p.ratio,mul_zero]
  have v : cosine D c c=1:=inv_mul_cancel₀ n
  rw [two_mul,add_mul,i.add,i.add,i.add,prodD i,pow_two,pow_two,
    prodD i,prodD i,i.one,u,v] at j
  refine ⟨i.scale _,?_,z⟩
  rw [logD,eta]
  have g:=p.nz
  field_simp
  linear_combination -j/2

lemma Parameters.change (p : Parameters D k u v L) (q : Clock (logD D c L s) s) :
    Change q (cosine D c) (eta L s) := by
  have a:=(p.transfer s c).ratio
  refine ⟨fun _=>rfl,?_,div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ q.nz)) p.nz⟩
  rw [eta,div_eq_mul_inv,prodD q.law,q.law.neg,powerD q.law,q.moves,
    LineResidue.inv q.law p.nz,a]
  norm_num
  ring

end
end Three.RatioForces
