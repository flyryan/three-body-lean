import DilationCone

/-! A relation among the three distances forces a missing position change at a triangle. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial
variable {a b c d : ℝ}


lemma distort (n : ∃ r∈S, area r≠0) (v : Shape.lengths S) : limited S := by
  obtain ⟨r,k,z⟩ := n
  obtain ⟨f,b,t⟩ := v
  let J : Ideal SidePoly := ⨅ q∈S, RingHom.ker (eval (RealPhase.dist q.1.pair))
  have j : f∈J := by
    simp only [J,Ideal.mem_iInf,RingHom.mem_ker]
    exact t
  obtain ⟨g,w,l⟩ := compress j b
  have e : squared g∈positionEquations S := by
    intro q u
    rw [eval_squares]
    exact (show J ≤ RingHom.ker (eval (RealPhase.dist q.1.pair)) from iInf₂_le q u) w
  refine ⟨_,e,r,k,?_⟩
  by_contra! h
  apply l
  apply MvPolynomial.funext_set (fun _ => Set.Ioo (1:ℝ) 2)
    (fun _ => Set.Ioo_infinite (by norm_num))
  intro u p
  obtain ⟨a,b,c,d,i⟩ := Restriction.lengths (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) z
    (s:=u) (fun j => p j (Set.mem_univ _))
  rw [map_zero,←i,←eval_squares]
  exact h a b c d

end
end Three.Dilation
