module

public import LineCurve.Descent

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial


open LineGuard
abbrev Eqn := MvPolynomial (Fin 2) ℤ

def center : Fin 2→ℕ := ![3,6]
def residues (n : ℕ) : Eqn →ₐ[ℤ] ZMod n := aeval (fun i=>(center i : ZMod n))

/-- The factors need not be units at the same prime. -/
def Safe (p : Eqn) : Prop :=
  ∃ q r : Eqn,p=q*r ∧ residues 31 q≠0 ∧ residues 67 r≠0

lemma unit : Safe 1 := ⟨1,1,(one_mul _).symm,by rw [map_one];exact one_ne_zero,
  by rw [map_one];exact one_ne_zero⟩

lemma safe_mul (p q : Eqn) (h : Safe p) (k : Safe q) : Safe (p*q) := by
  obtain ⟨a,b,rfl,c,d⟩:=h
  obtain ⟨e,f,rfl,g,j⟩:=k
  refine ⟨a*e,b*f,by ring,?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero c g
  rw [map_mul]
  exact mul_ne_zero d j

theorem charts {G : LineChart.Frame}
    (h : ∀ p:Eqn,Safe p → aeval ![G.u,G.v] p≠0) :
    LineSite.Chart G ∧ LineFold.Chart G := by
  constructor
  · obtain ⟨A,c,a⟩:= supply (n:=31) (fun f g=>LineSite.siteTo f g) ![G.u,G.v] center
      (by
        intro p hp
        by_contra k
        exact h p ⟨p,1,(mul_one p).symm,k,by rw [map_one];exact one_ne_zero⟩ hp)
    have r (i : Fin 2) : LineSite.Falls A (![G.u,G.v] i) (center i:LineSite.K31) := by
      rw [LineSite.Falls,map_natCast]
      exact a i
    exact ⟨A,c,r 0,r 1⟩
  obtain ⟨A,c,a⟩:= supply (n:=67) (fun f g=>LineGuard.specialize f g) ![G.u,G.v] center
    (by
      intro p hp
      by_contra k
      exact h p ⟨1,p,(one_mul p).symm,by rw [map_one];exact one_ne_zero,k⟩ hp)
  have r (i : Fin 2) : Red A (![G.u,G.v] i) (center i:F) := by
    rw [Red,map_natCast]
    exact a i
  exact ⟨A,c,r 0,r 1⟩

end

end LineCurve
