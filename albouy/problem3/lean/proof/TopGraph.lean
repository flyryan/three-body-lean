import TopParts

/-! Matching homogeneous degrees is still valid modulo T, which
is homogeneous. The unknowns a,b in the additive span are ordinary
polynomials. Only the consistency test uses the cone ideal. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {F T B : Poly K}

inductive TopSpan (D Z : hypersurface F → hypersurface F) (s : ℕ) :
    Poly K → Poly K → Prop
  | single {n a b} : TopPair D Z s n a b → TopSpan D Z s a b
  | sum {a b c e} : TopSpan D Z s a b → TopSpan D Z s c e → TopSpan D Z s (a+c) (b+e)

variable {D Z : hypersurface F → hypersurface F} {s : ℕ} {a b c e : Poly K}

namespace TopSpan
variable (f : Compatible B D Z)
include f

lemma neg (h : TopSpan D Z s a b) : TopSpan D Z s (-a) (-b) := by
  induction h with
  | single h => exact single (h.neg f)
  | sum _ _ i j => rw [neg_add,neg_add];exact sum i j

lemma mul (x : TopSpan D Z s a b) (y : TopSpan D Z s c e) :
    TopSpan D Z s (a*c) (b*c+a*e) := by
  induction x with
  | @single n a b h =>
    induction y with
    | single k => exact single (h.mul f k)
    | sum _ _ i j => rw [mul_add,mul_add,mul_add,add_add_add_comm];exact sum i j
  | sum _ _ i j => rw [add_mul,add_mul,add_mul,add_add_add_comm];exact sum i j

lemma component (x : TopSpan D Z s a b) (n : ℕ) :
    TopPair D Z s n (HC n a) (HC (n+s) b) := by
  induction x with
  | @single m a b h =>
    obtain ⟨p,q,w,rfl,rfl⟩ := h
    rw [hc_hom (homhc _ _),hc_hom (homhc _ _)]
    by_cases e : n=m
    · subst m;simp only [↓reduceIte];exact ⟨p,q,w,rfl,rfl⟩
    · simp only [Nat.add_right_cancel_iff,e,↓reduceIte]
      exact TopPair.zero f _
  | sum _ _ i j =>
    unfold HC
    rw [map_add,map_add]
    exact i.add f j

omit f in
lemma low (x : TopSpan D Z s a b) {n} (lt : n<s) : HC n b=0 := by
  induction x with
  | @single m a b h =>
    obtain ⟨_,_,_,_,rfl⟩ := h
    exact (hc_hom (homhc _ _) _).trans (ite_eq_right (by omega))
  | sum _ _ i j => unfold HC at *;rw [map_add,i,j,zero_add]

variable (l : LeadingBranch F T B) (h : Hom 2 T) (u : Raised B D Z s)
include l h u

lemma unique (x : TopSpan D Z s a b) (z : T∣a) : T∣b := by
  conv => rhs;rw [←expand b _ le_rfl]
  apply Finset.dvd_sum
  intro n _
  by_cases t : n<s
  · rw [x.low t];exact dvd_zero _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt t)
  exact (x.component f m).unique f l u (piece_dvd h z m)

variable {E : Type} [Field E] {ψ : Poly K →+* E} (ker : ∀ p, ψ p=0 ↔ T∣p)
include ker

def graph (f : Compatible B D Z) (l : LeadingBranch F T B) (h : Hom 2 T)
    (u : Raised B D Z s) (ker : ∀ p, ψ p=0 ↔ T∣p) : Jet E where
  atPair x y := ∃ a b, TopSpan D Z s a b ∧ ψ a=x ∧ ψ b=y
  one := ⟨1,0,single (TopPair.one f),map_one _,map_zero _⟩
  add := by
    rintro _ _ _ _ ⟨a,b,x,rfl,rfl⟩ ⟨c,e,y,rfl,rfl⟩
    exact ⟨_,_,sum x y,map_add _ _ _,map_add _ _ _⟩
  neg := by
    rintro _ _ ⟨a,b,x,rfl,rfl⟩
    exact ⟨_,_,x.neg f,map_neg _ _,map_neg _ _⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,x,rfl,rfl⟩ ⟨c,e,y,rfl,rfl⟩
    exact ⟨_,_,x.mul f y,map_mul _ _ _,by rw [map_add,map_mul,map_mul]⟩
  atZero := by
    rintro _ ⟨a,b,x,z,rfl⟩
    exact (ker _).mpr (x.unique f l h u ((ker _).mp z))

theorem leading [CharZero E] :
    ∃ U : E → E, Law U ∧
      ∀ n p q, Attained D Z s n p q → U (ψ (HC n p))=ψ (HC (n+s) q) := by
  obtain ⟨U,d,ext⟩ := (graph f l h u ker).total
  exact ⟨U,d,fun _ _ _ w => ext _ _ ⟨_,_,single ⟨_,_,w,rfl,rfl⟩,rfl,rfl⟩⟩

#print axioms leading
end TopSpan
end
end Three
