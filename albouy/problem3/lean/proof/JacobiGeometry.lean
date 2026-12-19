import JacobiSystem

/-! Checking the shape hypotheses and the survival of vertical velocities. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {S : System E} {F Z : E → E}

namespace System.Newton
variable (q : S.Newton F)
include q

omit [IsStrictOrderedRing E] in
lemma constants (z : Delta S.c Z) (i) :
    Z ((S.model F).L i)=0 ∧ Z ∘ (S.model F).p i=0 := by
  have k := q.fit.constant z.fixed
  apply fixed_point z
  · fin_cases i
    · exact k.a
    · exact k.c
    change Z (S.g.a+S.g.c)=0
    rw [z.law.add,k.a,k.c,zero_add]
  fin_cases i
  · exact z.law.zero
  · exact k.b
  exact k.b

theorem geometry : (S.model F).Geometry S.c := by
  refine ⟨fun _ d => d.fixed _,fun i _ d => (q.constants d i).2,
    fun i _ d => (q.constants d i).1,fun _ _ d => d.fixed _,
    fun i => unit (factor_pos q.fit i).ne',fun _ => rfl,
    fun i j t => split (factor_pos q.fit i).ne' (factor_pos q.fit j).ne'
      (S.g.det i j t) (q.fit.dot _ _),q.area.radius,mul_ne_zero two_ne_zero q.area.nz,
    fun i => (q.lengths i).trans (length S.x S.y S.s (factor_pos q.fit i).ne'),
    q.energy,q.area.speed q.time.law q.angular⟩

theorem signs : (S.model F).Positive :=
  ⟨q.area.positive,fun i => div_pos (factor_pos q.fit i) (by norm_num),
    fun i => Jacobi.positive S.c (S.m.coupling_pos (Mix.edge i)),q.positive⟩

theorem vary (z : Delta S.c Z) (x : Z ∘ S.x=0) (y : Z ∘ S.y=0)
    (u : ¬(Z ∘ (F ∘ S.x)=0 ∧ Z ∘ (F ∘ S.y)=0)) : (S.model F).Variation S.c Z :=
  ⟨z,q.area.fixed z.law x y,q.area.active q.time.law z.law q.angular x y u⟩

end System.Newton
end
end Three.Jacobi
