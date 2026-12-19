import HorizontalMoves

/-! Their commutator supplies the missing fourth direction.
Consequently every infinitesimal change of column basis is allowed. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial
variable {I : Ideal R} {a b c d e f g h : ℝ}

lemma Holds.mix (s : Holds I a b c d) (t : Holds I e f g h) (x y : ℝ) :
    Holds I (x*a+y*e) (x*b+y*f) (x*c+y*g) (x*d+y*h) := by
  obtain ⟨D,u,m,l,i,j⟩ := s
  obtain ⟨E,v,n,k,p,q⟩ := t
  refine ⟨_,(u.scale (C x)).plus (v.scale (C y)),?_,?_,?_,?_⟩
  · intro r
    rw [m,n,mul_zero,mul_zero,zero_add]
  · intro r z
    exact I.add_mem (I.mul_mem_left _ (l _ z)) (I.mul_mem_left _ (k _ z))
  · intro r;rw [i,p];simp only [map_add,map_mul];ring
  · intro r;rw [j,q];simp only [map_add,map_mul];ring

lemma Holds.lie (s : Holds I a b c d) (t : Holds I e f g h) :
    Holds I (e*a+f*c-(a*e+b*g)) (e*b+f*d-(a*f+b*h))
      (g*a+h*c-(c*e+d*g)) (g*b+h*d-(c*f+d*h)) := by
  obtain ⟨D,u,m,l,i,j⟩ := s
  obtain ⟨E,v,n,k,p,q⟩ := t
  refine ⟨bracket D E,law_bracket u v,?_,?_,?_,?_⟩
  · intro r;rw [bracket,m,n,u.zero,v.zero,sub_zero]
  · intro r z
    exact I.sub_mem (l _ (k _ z)) (k _ (l _ z))
  · intro r
    rw [bracket,p,i,u.add,v.add,prodD u,prodD u,prodD v,prodD v,m,m,n,n,i,j,p,q]
    simp only [map_sub,map_add,map_mul];ring
  · intro r
    rw [bracket,q,j,u.add,v.add,prodD u,prodD u,prodD v,prodD v,m,m,n,n,i,j,p,q]
    simp only [map_sub,map_add,map_mul];ring

structure All (I : Ideal R) : Prop where
  xx : Holds I 1 0 0 0
  xy : Holds I 0 1 0 0
  yx : Holds I 0 0 1 0
  yy : Holds I 0 0 0 1

lemma Holds.split (r : Holds I a 0 (-b) 0) (s : Holds I 0 (-b) 0 c)
    (z : Holds I (-b) a c (-b)) (k : b≠0) :
    Holds I (-b) 0 c 0 ∧ Holds I 0 a 0 (-b) := by
  have w := r.lie s
  have v : Holds I (b^2) (a*b) (-(b*c)) (-(b^2)) := by
    convert w using 1 <;> ring
  constructor
  · convert z.mix v (1/2) (-(1/(2*b))) using 1 <;> field_simp <;> ring
  · convert z.mix v (1/2) (1/(2*b)) using 1 <;> field_simp <;> ring

lemma Holds.complete (r : Holds I a 0 (-b) 0) (s : Holds I 0 (-b) 0 c)
    (z : Holds I (-b) a c (-b)) (k : b≠0) (w : a*c-b*b≠0) : All I := by
  obtain ⟨p,q⟩ := r.split s z k
  let v := a*c-b*b
  have x : v≠0 := w
  constructor
  · convert r.mix p (c/v) (b/v) using 1 <;> field_simp <;> unfold v <;> ring
  · convert q.mix s (c/v) (b/v) using 1 <;> field_simp <;> unfold v <;> ring
  · convert r.mix p (b/v) (a/v) using 1 <;> field_simp <;> unfold v <;> ring
  · convert q.mix s (b/v) (a/v) using 1 <;> field_simp <;> unfold v <;> ring

variable {m : Data} {ℓ : V ℝ} {P : Ideal Phase} {S : Set Snapshot}

lemma all_moves (k : Low m h ℓ P) (p : P∈(equationsOf S).minimalPrimes)
    (ok : ∀ r∈S, m.Valid r) (s : m.Invariant P) : All (projection P) := by
  obtain ⟨u,v,w⟩ := motions k p ok s
  apply u.complete v w (inv_pos.mpr m.h₂).ne'
  rw [show α m*γ m-β m*β m=m.det by unfold α γ β det;ring]
  exact m.det_pos.ne'

#print axioms all_moves
end
end Three.RealPhase.Data.Restriction
