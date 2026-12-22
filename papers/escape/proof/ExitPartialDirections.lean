import ExitPartialLine

/-! A law holding on a whole real line kills its derivative in that direction. -/
namespace Three.ExitPartial
noncomputable section
open MvPolynomial ExitPlane ExitLift ExitRank ExitRate 
variable {E : Type} [Field E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {U V Z : Edge → E} {a b c : Edge → ℝ}


lemma along (k : ℝ →+* E) (s : E) (Z U : Edge→E) (f : Form) :
    push k s Z U f = weigh U (grad (value k s Z) f) := by
  have a (t) : push k s Z U (C t)=0 := by
    rw [push,line,const,RingHom.comp_apply,Polynomial.derivative_C,Polynomial.eval_zero]
  have b : push k s Z U (X none)=0 := by
    rw [push,line,at_time,Polynomial.derivative_C,Polynomial.eval_zero]
  have c (i) : push k s Z U (X (some i))=U i := by
    rw [push,line,coord]
    simp
  simpa only [zero_mul,zero_add] using chain (rule k s Z U) a 0 U b c f

theorem vanish {f : Form} (p : ∀ t : ℝ,value k s (slide Z U (k t)) f=0) :
    weigh U (grad (value k s Z) f)=0 := by
  have g : line k s Z U f=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective k.injective).mono
    rintro _ ⟨t,rfl⟩
    exact (trace k s Z U (k t) f).trans (p t)
  rw [←along,push,g,map_zero,Polynomial.eval_zero]

end
end Three.ExitPartial
