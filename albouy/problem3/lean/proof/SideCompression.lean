import NoncollinearPiece

/-! A nonzero polynomial relation between the three distances would
also give a nonzero relation between the three squared distances. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial

def doubled : SidePoly →+* SidePoly := eval₂Hom C (fun i => X i^2)
def squared : SidePoly →+* R := eval₂Hom C RealPhase.square

lemma integral_sides : Algebra.IsIntegral doubled.range SidePoly := by
  have g {f : SidePoly} (e : f∈doubled.range) : IsIntegral doubled.range f :=
    isIntegral_algebraMap (x:=(⟨f,e⟩:doubled.range))
  constructor
  intro f
  induction f using MvPolynomial.induction_on with
  | C r => exact g ⟨C r,eval₂Hom_C _ _ _⟩
  | add p q r t => exact r.add t
  | mul_X p i r => exact r.mul (IsIntegral.of_pow (n:=2) (by decide)
      (g ⟨X i,eval₂Hom_X' _ _ _⟩))

lemma compress {I : Ideal SidePoly} {f} (u : f∈I) (n : f≠0) :
    ∃ g, doubled g∈I ∧ doubled g≠0 := by
  let := integral_sides
  have v : (⊥ : Ideal SidePoly)<I := lt_of_le_not_ge bot_le (fun z => n (Ideal.mem_bot.mp (z u)))
  have s := Ideal.IsIntegral.under_lt_under (R:=doubled.range) v
  obtain ⟨b,k,t⟩ := Set.exists_of_ssubset (show
     ((⊥ : Ideal SidePoly).under doubled.range : Set doubled.range) ⊂
       (I.under doubled.range : Set doubled.range) from s)
  have r : b.val∈I := k
  have a : b.val≠0 := fun e => t (Ideal.mem_bot.mpr (show algebraMap doubled.range SidePoly b=0 from e))
  obtain ⟨g,w⟩ := b.property
  exact ⟨g,by rwa [w],by rwa [w]⟩

lemma squared_eq (g) : embedQ (squared g)=sideMap (doubled g) := by
  have t : embedQ.comp squared=sideMap.comp doubled := by
    apply MvPolynomial.ringHom_ext
    · intro t
      rw [RingHom.comp_apply,RingHom.comp_apply,squared,doubled,sideMap,eval₂Hom_C,
        eval₂Hom_C,eval₂Hom_C]
      rfl
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,squared,doubled,sideMap,eval₂Hom_X',
        eval₂Hom_X',map_pow,eval₂Hom_X',pow_two,root_square i,embedQ,RingHom.comp_apply,RealPhase.square,map_dot,map_dot]
      rfl
  exact DFunLike.congr_fun t _

lemma eval_squares (g) (v) : eval v (squared g)=eval (dist v) (doubled g) := by
  have t : (eval v).comp squared=(eval (dist v)).comp doubled := by
    apply MvPolynomial.ringHom_ext
    · intro t
      rw [RingHom.comp_apply,RingHom.comp_apply,squared,doubled,eval₂Hom_C,
        eval₂Hom_C,eval_C,eval_C]
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,squared,doubled,eval₂Hom_X',
        eval₂Hom_X',map_pow,eval_X,pow_two,dist_sq]
  exact DFunLike.congr_fun t _

#print axioms compress
end
end Three.RealPhase.Data.Restriction
