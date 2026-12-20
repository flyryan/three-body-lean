import RoundPairing

/-! A common coefficient for two independent horizontal tests. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o) (n : RadialNormal m g Q N o)
include v n


lemma initial :
    Oval.weight m g (F ∘ N) (Z ∘ U)=0 := by
  have w := congrArg F (n.orthogonal _ v.toMotion.tangent)
  rwa [metric_rate m v.flow,n.orthogonal _ v.toMotion.transported,
    add_zero,v.flow.law.zero] at w

lemma interchanged :
    Oval.weight m g (Z ∘ (Z ∘ (F ∘ N))) (Z ∘ U)=
    Oval.weight m g (Z ∘ (F ∘ N)) (Z ∘ (Z ∘ U)) := by
  have k := v.vertical.br v.flow
  have b := station v n v.flow v.vertical v.fixed
  have j := station v n k v.vertical v.fixed
  have e := exchange n (v.vertical.br k) k
  rw [j.1,j.2,b.1,v.toMotion.direction] at e
  exact e

lemma curvature :
    ∃ k : E,
    Oval.weight m g (bracket Z F ∘ N) (Z ∘ U)=k*Oval.weight m g (Z ∘ U) (Z ∘ U) ∧
    Oval.weight m g (bracket Z F ∘ N) (Z ∘ (Z ∘ U))=
      k*Oval.weight m g (Z ∘ U) (Z ∘ (Z ∘ U)) := by
  have a := twice_zero v.vertical v.energy
  have z : Oval.weight m g U (Z ∘ (Z ∘ U))≠0 := by
    intro e
    rw [e,add_zero] at a
    exact (Oval.positive m g v.active).ne' a
  have j : allowed m g Q (Z ∘ (Z ∘ U)) := ⟨v.toMotion.second,v.toMotion.zero_second⟩
  have s := j.vertical v.vertical v.fixed
  have i := _root_.Three.Dilation.pair v.toMotion.triangle (narrow_at v)
    v.toMotion.zero j.2 v.toMotion.tangent j.1 v.active v.toMotion.independent s.2 s.1
  refine ⟨Oval.weight m g (F ∘ N) (Z ∘ (Z ∘ U))/Oval.weight m g U (Z ∘ (Z ∘ U)),?_⟩
  rw [(station v n v.flow v.vertical v.fixed).1]
  exact match_pair v.vertical (initial v n) (interchanged v n) v.energy rfl
    (div_mul_cancel₀ _ z).symm i

end
end Three.Round
