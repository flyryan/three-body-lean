import ExitRowsDifferentiate

/-! Divide out one coefficient, then remove its index by differentiation. -/
namespace Three.ExitRows
noncomputable section
open ExitRate
variable {E ι : Type} [Field E] [Fintype ι] {s x : E} {D W : E → E} {f a : ι → E}


theorem supported (l : Law D) (t : D s=1) (g : ∀ i,rigid D s (D (f i)))
    (u : separates D s f) (I : Finset ι) (p : relation D s f a)
    (m : ∀ i,i∉I → a i=0) : ∀ i,a i=0 := by
  classical
  induction I using Finset.induction_on generalizing a with
  | empty => exact fun i=>m i (Finset.notMem_empty _)
  | @insert i I hi ih =>
    by_cases e : a i=0
    · apply ih p
      intro j w
      by_cases z : j=i
      · rwa [z]
      exact m j (by simp [z,w])
    let b (j : ι) := (a i)⁻¹*a j
    have h : relation D s f b := p.scale _
    have one : b i=1 := inv_mul_cancel₀ e
    have small (j : ι) (w : j∉I) : D (b j)=0 := by
      by_cases z : j=i
      · rw [z,one,l.one]
      rw [show b j=0 by simp [b,m j (by simp [z,w])],l.zero]
    have r:=ih (h.derivative l t g) small
    exact False.elim (one_ne_zero (one.symm.trans (u b r (h.constant r) i)))

end
end Three.ExitRows
