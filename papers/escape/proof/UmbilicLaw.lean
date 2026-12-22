import RadialFinal

/-! Relative derivations and infinitesimal tangent directions.
A derivation in this file need not be physical time. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {D T F Z : E → E}
  {x v w n : V E} {a b : E}

structure Delta (c : ℝ →+* E) (D : E → E) : Prop where
  law : Law D
  fixed : ∀ r, D (c r)=0

def Rigid (c : ℝ →+* E) (a : E) : Prop := ∀ D, Delta c D → D a=0
def Fixed (c : ℝ →+* E) (x : V E) : Prop := ∀ D, Delta c D → D ∘ x=0

lemma Delta.sub (d : Delta c D) (t : Delta c T) : Delta c (fun p => D p-T p) :=
  ⟨d.law.minus t.law,fun r => by rw [d.fixed,t.fixed,sub_zero]⟩

lemma Delta.scale (d : Delta c D) (a : E) : Delta c (fun p => a*D p) :=
  ⟨d.law.scale a,fun r => by rw [d.fixed,mul_zero]⟩

lemma Delta.br (d : Delta c D) (t : Delta c T) : Delta c (bracket D T) := by
  refine ⟨law_bracket d.law t.law,?_⟩
  intro r
  rw [bracket,d.fixed,t.fixed,d.law.zero,t.law.zero,sub_zero]

lemma killInv (d : Law D) (u : D a=0) : D a⁻¹=0 := by
  by_cases z : a=0
  · rw [z,inv_zero,d.zero]
  have k := congrArg D (mul_inv_cancel₀ z)
  rw [prodD d,u,zero_mul,zero_add,d.one] at k
  exact (mul_eq_zero.mp k).resolve_left z

lemma killDiv (d : Law D) (u : D a=0) (s : D b=0) : D (a/b)=0 := by
  rw [div_eq_mul_inv,prodD d,u,killInv d s,zero_mul,mul_zero,zero_add]

lemma applied (d : Law D) (u : D ∘ x=0) (s : D ∘ v=0) : D (x ⋆₃ v)=0 := by
  rw [dif_dot d,u,s,zero_dot,dot_zero,zero_add]

lemma fix_br (t : Law T) (u : D ∘ x=0) :
    bracket D T ∘ x=D ∘ (T ∘ x) := by
  rw [br_vec,u,dif_zero t,sub_zero]

lemma paired (k : ∀ A, Delta c A → n ⋆₃ (A ∘ x)=0)
    (d : Delta c D) (t : Delta c T) :
    (D ∘ n) ⋆₃ (T ∘ x)=(T ∘ n) ⋆₃ (D ∘ x) := by
  have a := congrArg D (k _ t)
  have b := congrArg T (k _ d)
  have r := k _ (d.br t)
  rw [dif_dot d.law,d.law.zero] at a
  rw [dif_dot t.law,t.law.zero] at b
  rw [br_vec,dot_sub] at r
  linear_combination a-b-r

end
end Three.Umbilic
