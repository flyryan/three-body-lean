import ShearPrimeRoot

/-! A proportionality between the squared distances with linear coefficients is trivial. -/
namespace Three.ShearPrime
noncomputable section
open Polynomial SquareClasses ZPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {p q r a b : E[X]} {x y v w : V E} {D : E → E} {d : Law D} {l h : E}


theorem vanish (s : Along D x y) (u : Low s.law l 1) (v : Low s.law h 1)
    (e : l*((x+y) ⋆₃ (x+y))=h*(x ⋆₃ x)) : l=0 ∧ h=0 := by
  obtain ⟨P,p₀,p₁,p₂⟩ := u
  obtain ⟨Q,q₀,q₁,q₂⟩ := v
  let J := track s.law
  have t := J.lines.sub_mem (J.lines.mul_mem p₀ s.shift.pos) (J.lines.mul_mem q₀ s.pos)
  have r := sub_eq_zero.mp (J.initial_zero t (by
    rw [eval_sub,eval_mul,eval_mul,p₂,q₂,qzero,qzero,e,sub_self]))
  obtain ⟨a,b,c,d⟩ := pair s.triangle s.unit
  have w : qline x y ∣ P := (a.dvd_or_dvd (show qline x y ∣ P*qline (x+y) y from
    r.symm ▸ dvd_mul_left _ _)).resolve_right c
  have z : qline (x+y) y ∣ Q := (b.dvd_or_dvd (show qline (x+y) y ∣ Q*qline x y from
    r ▸ dvd_mul_left _ _)).resolve_right d
  have f : P=0 := by
    by_contra n
    have j := natDegree_le_of_dvd w n
    rw [degree s.unit] at j
    omega
  have g : Q=0 := by
    by_contra n
    have j := natDegree_le_of_dvd z n
    rw [degree s.unit] at j
    omega
  rw [←p₂,←q₂,f,g,eval_zero]
  exact ⟨rfl,rfl⟩

end
end Three.ShearPrime
