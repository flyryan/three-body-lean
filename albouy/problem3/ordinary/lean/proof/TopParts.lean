import TopBound

/-! The additive and multiplicative rules for the leading graph.
The second coordinates are lifts of the derivative, chosen with a
degree bound. There is no canonical choice of the lift. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {F T B : Poly K}
  {D Z : hypersurface F → hypersurface F} {s n m : ℕ} {a b c e : Poly K}

def TopPair (D Z : hypersurface F → hypersurface F) (s n : ℕ) (a b : Poly K) :=
  ∃ p q, Attained D Z s n p q ∧ HC n p=a ∧ HC (n+s) q=b

namespace TopPair
variable (f : Compatible B D Z)
include f

lemma zero (n : ℕ) : TopPair D Z s n 0 0 := by
  refine ⟨0,0,?_,map_zero _,map_zero _⟩
  simp [Attained,f.law.zero,f.zlaw.zero]

lemma one : TopPair D Z s 0 1 0 := by
  refine ⟨1,0,?_,?_,map_zero _⟩
  · simp [Attained,f.law.one,f.zlaw.one]
  simp [HC,homogeneousComponent_zero]

lemma add (x : TopPair D Z s n a b) (y : TopPair D Z s n c e) :
    TopPair D Z s n (a+c) (b+e) := by
  obtain ⟨p,q,⟨dp,zp,pn,qn⟩,rfl,rfl⟩ := x
  obtain ⟨r,t,⟨dr,zr,rn,tn⟩,rfl,rfl⟩ := y
  refine ⟨p+r,q+t,⟨?_,?_,(totalDegree_add _ _).trans (max_le pn rn),
    (totalDegree_add _ _).trans (max_le qn tn)⟩,map_add _ _ _,map_add _ _ _⟩
  · rw [map_add,f.law.add,dp,dr,add_zero]
  rw [map_add,zp,zr,map_add,f.zlaw.add]

lemma neg (x : TopPair D Z s n a b) : TopPair D Z s n (-a) (-b) := by
  obtain ⟨p,q,⟨dp,zp,pn,qn⟩,rfl,rfl⟩ := x
  refine ⟨-p,-q,⟨?_,?_,by simpa using pn,by simpa using qn⟩,map_neg _ _,map_neg _ _⟩
  · rw [map_neg,f.law.neg,dp,neg_zero]
  rw [map_neg,zp,map_neg,f.zlaw.neg]

lemma mul (x : TopPair D Z s n a b) (y : TopPair D Z s m c e) :
    TopPair D Z s (n+m) (a*c) (b*c+a*e) := by
  obtain ⟨p,q,⟨dp,zp,pn,qn⟩,rfl,rfl⟩ := x
  obtain ⟨r,t,⟨dr,zr,rm,tm⟩,rfl,rfl⟩ := y
  refine ⟨p*r,q*r+p*t,⟨?_,?_,(totalDegree_mul _ _).trans (Nat.add_le_add pn rm),
    (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega))
      ((totalDegree_mul _ _).trans (by omega)))⟩,top_mul pn rm,?_⟩
  · rw [map_mul,prodD f.law,dp,dr];ring
  · rw [map_add,map_mul,map_mul,zp,zr,map_mul,prodD f.zlaw]
  rw [HC,map_add]
  exact congrArg₂ (·+·) (by rw [show n+m+s=n+s+m by omega];exact top_mul qn rm)
    (by rw [Nat.add_assoc];exact top_mul pn tm)

lemma unique (v : LeadingBranch F T B) (u : Raised B D Z s)
    (x : TopPair D Z s n a b) (j : T∣a) : T∣b := by
  obtain ⟨_,_,h,rfl,rfl⟩ := x
  exact f.consistency v u h j

end TopPair
end
end Three
