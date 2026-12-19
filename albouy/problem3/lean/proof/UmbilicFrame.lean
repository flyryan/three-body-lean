import UmbilicRates

/-! A normal to a rank-two shape image and a time direction
with a vertical variation give the hypotheses of the surface theorem. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E} {x n v w : V E}
  {m : Model E}

def Limited (c : ℝ →+* E) (x : V E) :=
  ∀ A B C, Delta c A → Delta c B → Delta c C →
    ((A ∘ x) ×₃ (B ∘ x)) ⋆₃ (C ∘ x)=0

variable [LinearOrder E] [IsStrictOrderedRing E]
def Roots (E : Type) [Field E] [LinearOrder E] := ∀ a : E, 0<a → ∃ b, b*b=a

theorem sheet (r : Roots E) (g : m.Geometry c) (p : m.Positive) (f : m.Motion c F)
    (z : m.Variation c Z) (l : Limited c m.x) :
    ∃ n, Sheet c F Z m.x m.v (Z ∘ m.v) n := by
  let w := Z ∘ m.v
  let b := m.v ×₃ w
  have u : m.v≠0 := fun j => z.active (by rw [j,dif_zero z.move.law])
  have s := pos u
  have t := pos z.active
  have k : m.v ⋆₃ w=0 := g.fixed_v p z.move z.fixed
  have h : 0<b ⋆₃ b := by
    dsimp only [b]
    rw [cross_sq,k,zero_pow (by decide),sub_zero]
    exact mul_pos s t
  obtain ⟨a,j⟩ := r _ h
  have y : a≠0 := left_ne_zero_of_mul (j.trans_ne h.ne')
  refine ⟨a⁻¹ • b,f.time,z.move,f.speed,z.fixed,rfl,k,s.ne',t.ne',?_,?_,?_⟩
  · rw [mul_dot,dot_mul,←j]
    field_simp
  · exact show b ⋆₃ (a⁻¹ • b)≠0 from by rw [dot_mul];exact mul_ne_zero (inv_ne_zero y) h.ne'
  intro D d
  have q := l F (bracket Z F) D f.time (z.move.br f.time) d
  rw [fix_br f.time.law z.fixed,f.speed] at q
  exact (mul_dot _ _ _).trans ((congrArg (a⁻¹ * ·) q).trans (mul_zero _))

namespace Model.Geometry
variable (g : m.Geometry c) (p : m.Positive) (z : m.Variation c Z)
include g p z

lemma stable_normal (j : Z ∘ n=0) : Z (m.N n)=0 := by
  apply total_zero z.move.law
  intro i
  rw [prodD z.move.law,g.fixed_f p z.move z.fixed,zero_mul,zero_add,
    z.move.law.sub,applied z.move.law j z.fixed,prodD z.move.law,g.fixed_rho p z.move.law z.fixed,
    applied z.move.law j (g.lp i _ z.move),zero_mul,mul_zero,zero_add,sub_zero,mul_zero]

lemma stable_curvature (f : m.Motion c F) (s : Sheet c F Z m.x m.v w n) :
    Z (n ⋆₃ (F ∘ m.v))=0 := by
  rw [f.acceleration,dot_sub,dot_sub,dot_mul,dot_mul,dot_mul,s.normal,mul_zero,
    Model.normal,z.move.law.sub,z.move.law.sub,z.move.law.zero,
    prodD z.move.law,applied z.move.law s.steady z.fixed,mul_zero,add_zero,
    prodD z.move.law,dif_two z.move.law,g.stable_normal p z s.steady,zero_mul,mul_zero,zero_add]
  have t : Z (2*m.K)=0 := by
    rw [prodD z.move.law,dif_two z.move.law,g.changeK z.move,g.fixed_U p z.move z.fixed,
      zero_mul,mul_zero,mul_zero,zero_add]
  rw [killDiv z.move.law t (g.fixed_rho p z.move.law z.fixed),zero_mul,sub_zero,sub_zero]

theorem normal (r : Roots E) (f : m.Motion c F) (l : Limited c m.x) :
    ∃ n a b, Sheet c F Z m.x m.v (Z ∘ m.v) n ∧ Affine c m.x n a b := by
  obtain ⟨n,s⟩ := sheet r g p f z l
  obtain ⟨a,b,k⟩ := s.affine (g.stable_curvature p z f s)
  exact ⟨n,a,b,s,k⟩

end Model.Geometry
#print axioms Model.Geometry.normal
end
end Three.Umbilic
