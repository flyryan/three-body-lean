import JacobiProjection

/-! Sum the three pair identities before substituting the accelerations. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E]  

lemma sum_add (x y : V E) (u v : I → V E) :
    x ⋆₃ total u+y ⋆₃ total v=total (fun i => x ⋆₃ u i+y ⋆₃ v i) := by
  simp only [total,dot_add]
  ring

lemma sum_sub (x y : V E) (u v : I → V E) :
    x ⋆₃ total u-y ⋆₃ total v=total (fun i => x ⋆₃ u i-y ⋆₃ v i) := by
  simp only [total,dot_add]
  ring

lemma neg_dot (x y : V E) : x ⋆₃ (-y)= -(x ⋆₃ y) := by simp [dot3];ring

namespace System.Newton
variable [LinearOrder E] [IsStrictOrderedRing E]
  {S : System E} {F Z : E → E}
variable (q : S.Newton F)
include q

lemma contraction :
    S.x ⋆₃ S.field S.a+S.y ⋆₃ S.field S.b=(S.model F).U := by
  unfold System.field Model.U
  rw [sum_add]
  exact congrArg total (funext fun i => virialPart _ _ _ (q.lengths i))

lemma virial : F (F (size S.x S.y))=2*size (F ∘ S.x) (F ∘ S.y)-2*(S.model F).U := by
  have d := q.time.law
  rw [rate d,prodD d,dif_two d,d.add,dif_dot d,dif_dot d,q.force₁,q.force₂,
    neg_dot,neg_dot,←q.contraction,size]
  ring

lemma part₁ :
    S.x ⋆₃ S.field S.a-S.y ⋆₃ S.field S.b=(S.model F).force 0 := by
  unfold System.field
  rw [sum_sub]
  exact congrArg total (funext fun i =>
    horizontal₁ (S.k i) (S.r i) S.s S.x S.y (factor_pos q.fit i).ne')

lemma part₂ :
    S.x ⋆₃ S.field S.b+S.y ⋆₃ S.field S.a=(S.model F).force 1 := by
  unfold System.field
  rw [sum_add]
  exact congrArg total (funext fun i =>
    horizontal₂ (S.k i) (S.r i) S.s S.x S.y (factor_pos q.fit i).ne')

end System.Newton
end
end Three.Jacobi
