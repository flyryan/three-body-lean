import FibreAlign

/-! Split complex coordinates on the physical plane. Plus and minus
may be varied independently over an algebraically closed field. -/
namespace Three.RealPhase.Fibre.Axes
noncomputable section
variable {E : Type} [Field E] (A : Axes E) {x y : V E} {Z : E → E}

def comp (j : E) (u : V E) := A.e ⋆₃ u+j*(A.f ⋆₃ u)
abbrev plus (u : V E) := A.comp A.j u
abbrev minus (u : V E) := A.comp (-A.j) u
def lift (u v : E) := ((u+v)/2) • A.e+((v-u)*A.j/2) • A.f

lemma comp_add (j : E) (a b : V E) :
    A.comp j (a+b)=A.comp j a+A.comp j b := by rw [comp,dot_add,dot_add,comp,comp];ring
lemma comp_sub (j : E) (a b : V E) :
    A.comp j (a-b)=A.comp j a-A.comp j b := by rw [comp,dot_sub,dot_sub,comp,comp];ring
lemma comp_scale (j r : E) (a : V E) :
    A.comp j (r • a)=r*A.comp j a := by rw [comp,dot_mul,dot_mul,comp];ring
lemma comp_neg (j : E) (a : V E) : A.comp j (-a)= -A.comp j a := by
  simpa only [neg_smul,one_smul,neg_mul,one_mul] using A.comp_scale j (-1) a

lemma n_lift (u v) : A.n ⋆₃ A.lift u v=0 := by
  rw [lift,dot_add,dot_mul,dot_mul,A.ne,A.nf,mul_zero,mul_zero,add_zero]

lemma project [CharZero E] (u v) : A.plus (A.lift u v)=u ∧ A.minus (A.lift u v)=v := by
  have fe := (dot_comm A.f A.e).trans A.ef
  simp only [plus,minus,comp,lift,dot_add,dot_mul,A.ee,A.ff,fe,A.ef]
  constructor
  · linear_combination (v-u)/2*A.jj
  · linear_combination (u-v)/2*A.jj

lemma rebuild (h : A.n ⋆₃ x=0) :
    x=(A.e ⋆₃ x) • A.e+(A.f ⋆₃ x) • A.f := by
  apply sub_eq_zero.mp
  apply perp_zero (a:=A.e) (b:=A.f) (c:=A.n) (by rw [A.orient,A.nn];exact one_ne_zero)
  · rw [dot_sub,dot_add,dot_mul,dot_mul,A.ee,A.ef,mul_one,mul_zero,add_zero,sub_self]
  · rw [dot_sub,dot_add,dot_mul,dot_mul,dot_comm A.f A.e,A.ef,A.ff,mul_zero,mul_one,
      zero_add,sub_self]
  · rw [dot_sub,dot_add,dot_mul,dot_mul,A.ne,A.nf,h,mul_zero,mul_zero,add_zero,sub_zero]

lemma product (h : A.n ⋆₃ x=0) (y : V E) :
    A.plus x*A.minus y=x ⋆₃ y-A.j*(A.n ⋆₃ (x ×₃ y)) := by
  have d := congrArg (fun a => a ⋆₃ y) (A.rebuild h)
  rw [add_dot,mul_dot,mul_dot] at d
  rw [d,←A.orient,dot_cycle,cross_double,sub_dot,mul_dot,mul_dot,
    dot_comm x A.e,dot_comm x A.f,plus,minus,comp,comp]
  linear_combination -(A.f ⋆₃ x)*(A.f ⋆₃ y)*A.jj

lemma square (h : A.n ⋆₃ x=0) : A.plus x*A.minus x=x ⋆₃ x := by
  rw [A.product h,cross_self,dot_zero,mul_zero,sub_zero]

lemma separates [CharZero E] (h : A.n ⋆₃ x=0) :
    A.plus x=0 ∧ A.minus x=0 ↔ x=0 := by
  constructor
  · rintro ⟨u,v⟩
    simp only [plus,minus,comp] at u v
    have a : A.e ⋆₃ x=0 := by linear_combination (u+v)/2
    have b : A.f ⋆₃ x=0 := by linear_combination A.j/2*(v-u)+(A.f ⋆₃ x)*A.jj
    rw [A.rebuild h,a,b,zero_smul,zero_smul,zero_add]
  · rintro rfl
    simp [plus,minus,comp]

variable {A}
lemma Fixed.dcomp (f : A.Fixed Z) (z : Law Z) {j : E} (r : Z j=0) (u : V E) :
    Z (A.comp j u)=A.comp j (Z ∘ u) := by
  rw [comp,z.add,prodD z,dif_dot z,dif_dot z,f.2.1,f.2.2.1,r,zero_mul,zero_dot,
    zero_add,zero_add,zero_add,comp]

lemma Fixed.dplus (f : A.Fixed Z) (z : Law Z) (u : V E) :
    Z (A.plus u)=A.plus (Z ∘ u) := f.dcomp z f.2.2.2 u

lemma Fixed.dminus (f : A.Fixed Z) (z : Law Z) (u : V E) :
    Z (A.minus u)=A.minus (Z ∘ u) := f.dcomp z (by rw [z.neg,f.2.2.2,neg_zero]) u

lemma Fixed.on_plane (f : A.Fixed Z) (z : Law Z) (h : A.n ⋆₃ x=0) :
    A.n ⋆₃ (Z ∘ x)=0 := by
  have k := congrArg Z h
  rwa [dif_dot z,f.1,zero_dot,zero_add,z.zero] at k

end
end Three.RealPhase.Fibre.Axes
