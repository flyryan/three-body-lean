import ShapeRootFinal

/-! Simultaneous finite support for any list of algebraic coefficient readings. -/
namespace Three.ShapeField
noncomputable section
open Three RatioLocal SpaceLift LineValue LineTame LineAdjoin LineChart LinePolynomial ShapeRoot 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}
  {j : FieldOf (LineFlex.constants G.law) →+* E} 


def Later {R : Type} [Field R] [Algebra R E] (p : IntermediateField R E → Prop) : Prop :=
  ∃ T : IntermediateField R E, FiniteDimensional R T ∧ ∀ S,T≤S → p S

section
variable {R : Type} [Field R] [Algebra R E] {p q : IntermediateField R E → Prop}

lemma Later.and (h : Later p) (k : Later q) : Later (fun S => p S ∧ q S) := by
  obtain ⟨A,a,u⟩:=h
  obtain ⟨B,b,v⟩:=k
  exact ⟨A⊔B,IntermediateField.finiteDimensional_sup A B,
    fun S e=>⟨u S (le_trans le_sup_left e),v S (le_trans le_sup_right e)⟩⟩

lemma Later.always (h : ∀ S,p S) : Later p :=
  ⟨⊥,inferInstance,fun S _=>h S⟩

lemma Later.imp (h : Later p) (m : ∀ S,p S → q S) : Later q := by
  obtain ⟨A,a,u⟩:=h
  exact ⟨A,a,fun S e=>m S (u S e)⟩

lemma Later.elem [CharZero R] [IsAlgClosed E] (h : IsAlgebraic R x) :
    Later (fun S:IntermediateField R E=>x∈S) := by
  obtain ⟨S,g,_,b⟩:=LineAdjoin.split h
  exact ⟨S,g,fun _ e=>e b⟩

end

lemma zero_square {P : LineValue.Point K E} (f : Full P)
    (m : Value P (x^2) 0) : Value P x 0 := by
  have v : x∈P.S := by
    by_contra h
    have g:=P.S.mul_mem m.reg (inverse_at_pole h).reg
    have t:x≠0:=fun u=>h (u.symm ▸ P.S.zero_mem)
    rw [sq,mul_inv_cancel_right₀ t] at g
    exact h g
  obtain ⟨c,w⟩:=f _ v
  have e : c=0:=sq_eq_zero_iff.mp ((w.pow 2).unique m)
  exact e ▸ w

def Seen (G : Clock D s) (j : FieldOf (LineFlex.constants G.law) →+* E) (x a : E)
    (S : IntermediateField j.fieldRange E) : Prop :=
  ∀ P : LineValue.Point (LineFlex.constants G.law) S, Link G P (embedding S) → Full P →
    ∃ c,embedding S (P.i c)=a ∧ Lift (embedding S) P x c

end
end Three.ShapeField
