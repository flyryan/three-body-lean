import JacobiSum

/-! The complete shape equation including height. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {S : System E} {F Z : E → E}

namespace System.Newton
variable (q : S.Newton F)
include q

theorem motion : (S.model F).Motion S.c F := by
  apply finish q.geometry q.signs q.time rfl q.virial
  · change (F ∘ (F ∘ shape S.x S.y S.s)) 0=
      F (size S.x S.y)/size S.x S.y*(F ∘ shape S.x S.y S.s) 0-
      2*size (F ∘ S.x) (F ∘ S.y)/size S.x S.y*shape S.x S.y S.s 0-
      2*(S.model F).force 0
    rw [acc₁ q.time.law q.angular _ q.area.positive.ne',q.force₁,q.force₂,
      neg_dot,neg_dot,←q.part₁]
    ring
  change (F ∘ (F ∘ shape S.x S.y S.s)) 1=
    F (size S.x S.y)/size S.x S.y*(F ∘ shape S.x S.y S.s) 1-
    2*size (F ∘ S.x) (F ∘ S.y)/size S.x S.y*shape S.x S.y S.s 1-
    2*(S.model F).force 1
  rw [acc₂ q.time.law q.angular _ q.area.positive.ne',q.force₁,q.force₂,
    neg_dot,neg_dot,←q.part₂]
  ring

theorem mirror (r : Roots E) (l : Limited S.c (shape S.x S.y S.s))
    (z : Delta S.c Z) (x : Z ∘ S.x=0) (y : Z ∘ S.y=0)
    (u : ¬(Z ∘ (F ∘ S.x)=0 ∧ Z ∘ (F ∘ S.y)=0)) : (S.model F).Mirror :=
  classify r q.geometry q.signs q.motion (q.vary z x y u) l

#print axioms mirror

end System.Newton
end
end Three.Jacobi
