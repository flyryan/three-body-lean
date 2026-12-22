import JacobiOpposite

/-! A symmetry in the three collision directions identifies two equal
physical masses. Positivity rules out the other algebraic factor. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : Mix E} {c : ℝ →+* E}
  {i j k : I}

lemma cancel {a b d t : E} (x : 0<a) (y : 0<b) (z : 0<d)
    (u : (b+d)*t=2*b^2) (v : (a+d)*t=2*a^2) :
    a=b := by
  have p := add_pos (mul_pos x y) (mul_pos z (add_pos x y))
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a-b)*(a*b+d*(a+b))=0 by
    linear_combination ((a+d)/2)*u-((b+d)/2)*v)).resolve_right p.ne'

lemma recover (p : g.Fits m c) (x : j≠i) (y : k≠i) (z : k≠j)
    (v : point (g.dir i) (g.alt i) ⋆₃ point (g.dir k) (g.alt k)=
      point (g.dir j) (g.alt j) ⋆₃ point (g.dir k) (g.alt k)) :
    opposite m (Mix.edge i)=opposite m (Mix.edge j) ∧
      scale (g.dir i) (g.alt i)=scale (g.dir j) (g.alt j) := by
  have u := identity (factor_pos p i).ne' (factor_pos p k).ne'
  have w := identity (factor_pos p j).ne' (factor_pos p k).ne'
  rw [shared p x y z,self p x y z,v,mul_assoc] at u
  rw [shared p x.symm z y,self p x.symm z y,mul_assoc] at w
  have b := cancel (pos_inv c m i) (pos_inv c m j) (pos_inv c m k) u w
  refine ⟨inv_injective (c.injective b),?_⟩
  rw [scale,scale,self p x y z,self p x.symm z y,b]

namespace System.Newton
variable {S : System E} {F : E → E}

theorem isosceles (q : S.Newton F) (t : (S.model F).Mirror) :
    ∃ i j : I, i≠j ∧ opposite S.m (Mix.edge i)=opposite S.m (Mix.edge j) ∧ S.r i=S.r j := by
  obtain ⟨i,j,k,x,y,z,e,d⟩ := t
  obtain ⟨b,a⟩ := recover q.fit x y z d
  have h : (S.model F).L i=(S.model F).L j := a
  have l : (S.model F).r i ^ 2=(S.model F).r j ^ 2 := by
    rw [q.geometry.length i,q.geometry.length j,e,h]
  refine ⟨i,j,x.symm,b,?_⟩
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp l).resolve_right
    (ne_of_gt (lt_trans (neg_neg_of_pos (q.positive j)) (q.positive i)))

end System.Newton
end
end Three.Jacobi
