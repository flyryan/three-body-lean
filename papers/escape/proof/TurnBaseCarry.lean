import TurnBaseChain

/-! Extending two derivations preserves containment of their constant fields. -/
namespace Three.TurnBase
noncomputable section
open TurnMotion LineField ZPlane LogPole LinePole IsoConic IsoRatio Polynomial
variable {E L : Type*} [Field E] [Field L] {F W : E → E} {D V : L → L}
  {i : E →+* L} {x y u v d α β γ P Q : E} {z : L} {p : E[X]}


theorem transfer [CharZero E] (f : Law F) (w : Law W)
    (h : ∀ s, F s=0 → W s=0) (g : Law D) (l : Law V)
    (e : ∀ t, D (i t)=i (F t)) (r : ∀ t, V (i t)=i (W t))
    (u : AlgebraicOver i z) (b : D z=0) : V z=0 := by
  obtain ⟨p,a⟩:=LineMinimal.pick u
  have t:=coefficients f g e a b
  have y : byCoeff w p=0 := by
    ext n
    rw [byCoeff_at,coeff_zero]
    apply h
    rw [←byCoeff_at f,t,coeff_zero]
  have c:=chain w l r z p
  rw [a.root,l.zero,y,eval₂_zero,zero_add] at c
  apply (mul_eq_zero.mp c.symm).resolve_left
  intro k
  have m:=a.positive.ne'
  exact (natDegree_derivative_lt m).not_ge (a.minimal _
    (fun j => m (derivative_eq_zero.mp j)) k)

theorem lift [CharZero E] [Algebra E L] [Algebra.IsAlgebraic E L]
    (f : Law F) (w : Law W) (h : ∀ s, F s=0 → W s=0) (g : Law D) (l : Law V)
    (e : ∀ t, D (algebraMap E L t)=algebraMap E L (F t))
    (r : ∀ t, V (algebraMap E L t)=algebraMap E L (W t)) :
    ∀ s,D s=0 → V s=0 := by
  intro s b
  apply transfer f w h g l e r _ b
  obtain ⟨p,o,hp⟩:=Algebra.IsAlgebraic.isAlgebraic (R:=E) s
  rw [aeval_def] at hp
  exact ⟨p,o,hp⟩

end
end Three.TurnBase
