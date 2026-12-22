import RigidityRecover

/-! Product rule and the two-dimensional Cayley–Hamilton identity for the force matrix. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


lemma change_pull (m : Data) (h : Delta g D) (f : Edge → E) (Q : Idx → E) :
    D ∘ pull m g f Q=pull m g (D ∘ f) Q+pull m g f (D ∘ Q) := by
  funext k
  rcases k with i|i <;>
    simp only [pull,mix,aa,ab,ba,bb,pack,Ruler.x,Ruler.y,Sum.elim_inl,Sum.elim_inr,
      Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.law.add,prodD h.law,
      h.law.neg,h.law.sub,h.fixed] <;> ring

lemma twice_mix (Q : Idx → E) (a b c d : E) :
    mix (mix Q a b c d) a b c d=(a+d) • mix Q a b c d-(a*d-b*c) • Q := by
  funext k
  rcases k with i|i <;>
    simp only [mix,pack,Ruler.x,Ruler.y,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

lemma repeated (m : Data) (g : ℝ →+* E) (f : Edge → E) (Q : Idx → E) :
    ∃ s t : E, pull m g f (pull m g f Q)=s • pull m g f Q-t • Q :=
  ⟨_,_,twice_mix Q (aa m g f) (ab m g f) (ba m g f) (bb m g f)⟩

end
end Three.Rigidity
