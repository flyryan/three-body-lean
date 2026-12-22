import Weight

/-! A ring derivative of a phase polynomial is determined by its
values on the twelve position and velocity generators together
with the constants. The three nonzero distance roots introduce
no extra degree of freedom. -/

namespace Three
noncomputable section
open MvPolynomial SquareClasses

section operations
variable {A E : Type*} [CommRing A] [CommRing E] {φ : A →+* E}
   {D U : A → E}

lemma Rule.plus (d : Rule φ D) (u : Rule φ U) :
    Rule φ (fun p => D p+U p) := by
  constructor <;> intro p q
  · rw [d.add,u.add];ring
  · rw [d.mul,u.mul];ring

lemma Rule.minus (d : Rule φ D) (u : Rule φ U) :
    Rule φ (fun p => D p-U p) := by
  constructor <;> intro p q
  · rw [d.add,u.add];ring
  · rw [d.mul,u.mul];ring

lemma Rule.scale (d : Rule φ D) (x : E) : Rule φ (fun p => x*D p) := by
  constructor <;> intro p q
  · rw [d.add,mul_add]
  · rw [d.mul];ring

lemma Rule.pre {B : Type*} [CommRing B] (d : Rule φ D) (i : B →+* A) :
    Rule (φ.comp i) (D ∘ i) := by
  constructor <;> intro p q
  · simp [d.add]
  · simp [d.mul]

def Rule.ker (d : Rule φ D) : Subring A where
  carrier := {x | D x=0}
  zero_mem' := d.zero
  one_mem' := d.one
  add_mem' := by
    intro a b ha hb
    exact (d.add _ _).trans (by rw [show D a=0 from ha,show D b=0 from hb,add_zero])
  neg_mem' := by
    intro a ha;exact (d.neg a).trans (by rw [show D a=0 from ha,neg_zero])
  mul_mem' := by
    intro a b ha hb
    exact (d.mul _ _).trans (by rw [show D a=0 from ha,show D b=0 from hb,zero_mul,mul_zero,zero_add])

variable {K : Type*} [Field K] {i : K →+* E} {U : K → E}

lemma Rule.field (u : Rule i U) : FieldInside u.ker := by
  intro x hx nx
  refine ⟨x⁻¹,?_,mul_inv_cancel₀ nx⟩
  change U x⁻¹=0
  have e := u.mul x x⁻¹
  rw [mul_inv_cancel₀ nx,u.one,show U x=0 from hx,zero_mul,zero_add] at e
  simpa only [mul_zero,←mul_assoc,←map_mul,inv_mul_cancel₀ nx,map_one,one_mul] using
    congrArg (fun a => i x⁻¹*a) e.symm

lemma Rule.root [CharZero K] (u : Rule i U) {r} (h : r*r∈u.ker) (n : r*r≠0) :
    r ∈ u.ker := by
  change U r=0
  have e : i (2*r)*U r=0 := by
    rw [map_mul,map_ofNat]
    exact (show (2:E)*i r*U r=U (r*r) by rw [u.mul];ring).trans h
  have nr := mul_ne_zero (show (2:K)≠0 by norm_num) (left_ne_zero_of_mul n)
  simpa only [mul_zero,←mul_assoc,←map_mul,inv_mul_cancel₀ nr,map_one,one_mul] using
    congrArg (fun a => i (2*r)⁻¹*a) e
end operations

variable {K E : Type*} [Field K] [CommRing E] {P : Cover K}
    {φ : Poly K →+* E} {D U : Poly K → E}
def Cover.pos (P : Cover K) (i : Idx) : Poly K := C (pack P.x P.y i)

theorem Rule.coordinates [CharZero K] (d : Rule φ D) (u : Rule φ U)
    (c : ∀ a∈P.base, D (C a)=U (C a)) (q : ∀ i, D (P.pos i)=U (P.pos i))
    (v : ∀ i, D (X i)=U (X i)) : D=U := by
  let t := d.minus u
  let s := t.pre C
  have a : P.base ≤ s.ker := fun _ h => sub_eq_zero.mpr (c _ h)
  have x (j) : P.x j∈s.ker := sub_eq_zero.mpr (q (Sum.inl j))
  have y (j) : P.y j∈s.ker := sub_eq_zero.mpr (q (Sum.inr j))
  have z (j) : (P.x+P.y) j∈s.ker := s.ker.add_mem (x j) (y j)
  have all := P.generated s.ker a x y
    (s.root (P.ax.symm ▸ dot_mem x) (P.ax.trans_ne P.nx))
    (s.root (P.byy.symm ▸ dot_mem y) (P.byy.trans_ne P.ny))
    (s.root (P.cz.symm ▸ dot_mem z) (P.cz.trans_ne P.nz)) s.field
  funext p
  apply sub_eq_zero.mp
  exact coefficients_in (L:=t.ker) (fun i => sub_eq_zero.mpr (v i)) (fun _ => all _)

section algebra
variable {A : Type*} [CommRing A] {S T : A → A}

def bracket (S T : A → A) (p : A) := S (T p) - T (S p)
lemma law_bracket (s : Law S) (t : Law T) : Law (bracket S T) := by
  constructor <;> intro p q
  · simp only [bracket,t.add,s.add];ring
  · simp only [bracket,RingHom.id_apply,prodD t,prodD s,t.add,s.add];ring

end algebra

variable {F : Poly K → Poly K}
lemma Free.pos (d : Free F P.x P.y) (i) : F (P.pos i)=X i := by
  cases i with
  | inl j => exact d.posX j
  | inr j => exact d.posY j

#print axioms Rule.coordinates
end
end Three
