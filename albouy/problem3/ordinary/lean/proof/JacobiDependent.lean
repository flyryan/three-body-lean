import JacobiRank

/-! Applying the shape theorem to an algebraic equation in the three lengths. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Model E} {c : ℝ →+* E} {F Z : E → E} {S : System E}

lemma limited_shape (g : m.Geometry c) (p : m.Positive) (l : Dependent c m.r) :
    Limited c m.x := by
  apply transfer (limited l)
  intro D d t
  have h (i) : m.p i ⋆₃ (D ∘ m.x)=D m.ρ := by
    have q := g.rate d i
    rw [show D (m.r i)=0 from congrFun t i,mul_zero] at q
    exact (sub_eq_zero.mp ((mul_eq_zero.mp q.symm).resolve_left (p.coeff i).ne')).symm
  have u := not_line (g.flat 0) (g.flat 1) (g.flat 2) (g.split 0 1 (by decide))
    (g.split 0 2 (by decide)) (g.split 1 2 (by decide)) (g.unit 0) (g.unit 1) (g.unit 2)
    (h 0) (h 1) (h 2)
  exact separated g.tri (g.flat 0) (g.flat 1) (g.split 0 1 (by decide))
    ((h 0).trans u) ((h 1).trans u) (by rw [g.radius d.law,u,mul_zero])

theorem System.Newton.pair (q : S.Newton F) (r : Roots E) (l : Dependent S.c S.r)
    (z : Delta S.c Z) (x : Z ∘ S.x=0) (y : Z ∘ S.y=0)
    (u : ¬(Z ∘ (F ∘ S.x)=0 ∧ Z ∘ (F ∘ S.y)=0)) :
    ∃ i j : I, i≠j ∧ opposite S.m (Mix.edge i)=opposite S.m (Mix.edge j) ∧ S.r i=S.r j :=
  q.isosceles (q.mirror r (limited_shape q.geometry q.signs l) z x y u)

#print axioms System.Newton.pair

end
end Three.Jacobi
