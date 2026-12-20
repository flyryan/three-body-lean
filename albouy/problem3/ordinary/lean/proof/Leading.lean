import Initial

/-! The additive span of the leading pairs is a well-defined
differential graph. Projection onto matching homogeneous degrees is
the consistency test. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K]

inductive Pieces (L : Subring (Poly K)) (Z : Poly K → Poly K) (s : ℕ) :
    Poly K → Poly K → Prop
  | single {n a b} : Piece L Z s n a b → Pieces L Z s a b
  | sum {a b c e} : Pieces L Z s a b → Pieces L Z s c e → Pieces L Z s (a+c) (b+e)

variable {L : Subring (Poly K)} {Z : Poly K → Poly K} {s : ℕ}
    {a b c e : Poly K}

namespace Pieces

lemma neg (d : Law Z) (h : Pieces L Z s a b) : Pieces L Z s (-a) (-b) := by
  induction h with
  | single h => exact single (h.neg d)
  | sum _ _ i j => rw [neg_add,neg_add];exact sum i j

lemma mul (d : Law Z) (le : Shifted L Z s)
    (x : Pieces L Z s a b) (y : Pieces L Z s c e) :
    Pieces L Z s (a*c) (b*c+a*e) := by
  induction x with
  | @single n a b h =>
    induction y with
    | single k => exact single (h.mul d le k)
    | sum _ _ i j => rw [mul_add,mul_add,mul_add,add_add_add_comm];exact sum i j
  | sum _ _ i j => rw [add_mul,add_mul,add_mul,add_add_add_comm];exact sum i j

lemma component (d : Law Z) (x : Pieces L Z s a b) (n : ℕ) :
    Piece L Z s n (HC n a) (HC (n+s) b) := by
  induction x with
  | @single m a b h =>
    obtain ⟨p,hp,pn,rfl,rfl⟩ := h
    rw [hc_hom (homhc _ _),hc_hom (homhc _ _)]
    by_cases e : n=m
    · subst m;simp only [↓reduceIte];exact ⟨p,hp,pn,rfl,rfl⟩
    · simp only [Nat.add_right_cancel_iff,e,↓reduceIte]
      exact Piece.zero d _
  | sum _ _ i j =>
    unfold HC
    rw [map_add,map_add]
    exact i.add d j

lemma low (x : Pieces L Z s a b) {n} (lt : n<s) : HC n b=0 := by
  induction x with
  | @single m a b h =>
    obtain ⟨p,_,_,_,rfl⟩ := h
    exact (hc_hom (homhc _ _) _).trans (ite_eq_right (by omega))
  | sum _ _ i j => unfold HC at *;rw [map_add,i,j,zero_add]

lemma unique (d : Law Z) (le : Shifted L Z s) (x : Pieces L Z s 0 b) : b=0 := by
  apply component_eq
  intro n
  have z (i : ℕ) : HC i (0:Poly K)=0 := map_zero _
  rw [z]
  by_cases low' : n<s
  · exact x.low low'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt low')
  have u := x.component d m
  rw [z] at u
  exact u.unique d le

def jet (d : Law Z) (le : Shifted L Z s) : Jet (Fr K) where
  atPair u v := ∃ a b, Pieces L Z s a b ∧ inc K a=u ∧ inc K b=v
  one := by
    refine ⟨1,0,single (n:=0) ⟨1,L.one_mem,by simp,?_,by simp [HC,d.one]⟩,map_one _,map_zero _⟩
    simp [HC,homogeneousComponent_zero]
  add := by
    rintro _ _ _ _ ⟨a,b,x,rfl,rfl⟩ ⟨c,e,y,rfl,rfl⟩
    exact ⟨_,_,sum x y,map_add _ _ _,map_add _ _ _⟩
  neg := by
    rintro _ _ ⟨a,b,x,rfl,rfl⟩
    exact ⟨_,_,x.neg d,map_neg _ _,map_neg _ _⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,x,rfl,rfl⟩ ⟨c,e,y,rfl,rfl⟩
    exact ⟨_,_,x.mul d le y,map_mul _ _ _,by rw [map_add,map_mul,map_mul]⟩
  atZero := by
    rintro _ ⟨a,b,x,z,rfl⟩
    have := inc_inj K (z.trans (map_zero (inc K)).symm)
    subst a
    rw [x.unique d le,map_zero]

theorem leading [CharZero K] (d : Law Z) (le : Shifted L Z s) :
    ∃ U : Fr K → Fr K, Law U ∧
      ∀ p∈L, ∀ n, p.totalDegree≤n → U (inc K (HC n p))=inc K (HC (n+s) (Z p)) := by
  obtain ⟨U,u,ext⟩ := (jet d le).total
  exact ⟨U,u,fun p hp n hn => ext _ _ ⟨_,_,single ⟨p,hp,hn,rfl,rfl⟩,rfl,rfl⟩⟩

end Pieces
#print axioms Pieces.leading
end
end Three
