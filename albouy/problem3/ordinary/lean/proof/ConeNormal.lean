import ConeStable

/-! A normal representative modulo a quadratic monic up to a scalar
in one distinguished velocity. This works over a coefficient ring,
which will later include the polynomial positions. -/
namespace Three
noncomputable section
open MvPolynomial

abbrev leadV : Idx := Sum.inl 0
variable {A B : Type} [CommRing A] [CommRing B] {p q T : Poly A}

def Short (p : Poly A) : Prop := degreeOf leadV p≤1
def OmitV (p : Poly A) : Prop := degreeOf leadV p=0

lemma vmap_le (k : A →+* B) (p : Poly A) :
    degreeOf leadV (MvPolynomial.map k p)≤degreeOf leadV p := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  apply Finset.sup_le
  intro m h
  exact Finset.le_sup (f:=fun m => m leadV) (support_map_subset k p h)

lemma OmitV.add (a : OmitV p) (b : OmitV q) : OmitV (p+q) :=
  Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le a.le b.le))
lemma OmitV.mul (a : OmitV p) (b : OmitV q) : OmitV (p*q) :=
  Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add a.le b.le))
lemma OmitV.neg (a : OmitV p) : OmitV (-p) := by unfold OmitV at *;rwa [degreeOf_neg]
lemma OmitV.map (a : OmitV p) (k : A →+* B) : OmitV (MvPolynomial.map k p) :=
  Nat.eq_zero_of_le_zero ((vmap_le k p).trans a.le)
lemma omitC (x : A) : OmitV (C x) := degreeOf_C _ _
lemma omitX [Nontrivial A] {j : Idx} (v : leadV≠j) : OmitV (X j : Poly A) :=
  degreeOf_X_of_ne v
lemma omitZero : OmitV (0:Poly A) := degreeOf_zero _
lemma Short.mul (a : Short p) (b : OmitV q) : Short (p*q) :=
  (degreeOf_mul_le _ _ _).trans (Nat.add_le_add a b.le)
lemma Short.scale (a : Short p) (x : A) : Short (C x*p) := by
  rw [mul_comm];exact a.mul (omitC _)
lemma Short.map (a : Short p) (k : A →+* B) : Short (MvPolynomial.map k p) :=
  (vmap_le k p).trans a
lemma Short.sub (a : Short p) (b : Short q) : Short (p-q) :=
  (degreeOf_sub_le _ _ _).trans (max_le a b)
lemma short_parts [Nontrivial A] (a : OmitV p) (b : OmitV q) : Short (p+X leadV*q) :=
  (degreeOf_add_le _ _ _).trans (max_le (a.le.trans (by decide))
    (Short.mul (by unfold Short;rw [degreeOf_X_self]) b))

def Solvable (T : Poly A) : Prop :=
  ∃ a b : Poly A, OmitV a ∧ OmitV b ∧ ∃ v : A, IsUnit v ∧
    X leadV*X leadV=C v*T+(a+X leadV*b)

lemma Solvable.map (s : Solvable T) (k : A →+* B) : Solvable (MvPolynomial.map k T) := by
  obtain ⟨a,b,d,e,v,u,t⟩ := s
  refine ⟨_,_,d.map k,e.map k,_,u.map k,?_⟩
  simpa only [map_mul,map_add,map_X,map_C] using congrArg (MvPolynomial.map k) t

variable [Nontrivial A]
lemma Solvable.high (s : Solvable T) : ¬Short T := by
  obtain ⟨a,b,d,e,v,_,t⟩ := s
  intro n
  have h : Short (X leadV*X leadV:Poly A) :=
    t.symm ▸ (show Short (C v*T+(a+X leadV*b)) from
      (degreeOf_add_le _ _ _).trans (max_le (n.scale v) (short_parts d e)))
  unfold Short at h
  rw [←pow_two,degreeOf_X_self_pow] at h
  exact (by decide : ¬(2:ℕ)≤1) h

lemma Solvable.parts (s : Solvable T) (p : Poly A) :
    ∃ x y : Poly A, OmitV x ∧ OmitV y ∧ T∣p-(x+X leadV*y) := by
  obtain ⟨a,b,d,e,v,_,t⟩ := s
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨_,_,omitC c,omitZero,by rw [mul_zero,add_zero,sub_self];exact dvd_zero _⟩
  | add p q u w =>
    obtain ⟨x,y,h,l,r,m⟩ := u
    obtain ⟨z,k,g,f,o,n⟩ := w
    refine ⟨_,_,h.add g,l.add f,r+o,?_⟩
    linear_combination m+n
  | mul_X p j u =>
    obtain ⟨x,y,h,l,r,m⟩ := u
    by_cases hj : leadV=j
    · subst j
      refine ⟨_,_,d.mul l,h.add (e.mul l),r*X leadV+C v*y,?_⟩
      linear_combination X leadV*m+y*t
    · exact ⟨_,_,h.mul (omitX hj),l.mul (omitX hj),r*X j,by linear_combination X j*m⟩

lemma Solvable.reduce (s : Solvable T) (p : Poly A) : ∃ q, Short q ∧ T∣p-q := by
  obtain ⟨x,y,a,b,h⟩ := s.parts p
  exact ⟨_,short_parts a b,h⟩

lemma Short.zero [NoZeroDivisors A] (h : Short p) (s : Solvable T) (d : T∣p) : p=0 := by
  obtain ⟨q,rfl⟩ := d
  by_contra z
  apply s.high
  unfold Short at h ⊢
  rw [degreeOf_mul_eq (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at h
  omega

#print axioms Solvable.reduce
end
end Three
