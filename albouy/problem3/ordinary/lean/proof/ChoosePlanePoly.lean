import ZeroPlaneFinal

/-! A plane reflection acts by polynomial substitution on the twelve relative coordinates. -/
namespace Three.ChoosePlane
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace ZeroPlane MvPolynomial
variable {m : Data} {h : ℝ} {r t : Snapshot} {n e d : V ℝ} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


def component (d : V ℝ) (B : Fin 3 → Idx ⊕ Idx) (j : Fin 3) : CartesianRing :=
  X (B j) - C (2 / (d ⋆₃ d)) * ((C ∘ d) ⋆₃ (X ∘ B)) * C (d j)

def block (d : V ℝ) (a : Idx → Idx ⊕ Idx) : Idx → CartesianRing :=
  Sum.elim (component d (a ∘ Sum.inl)) (component d (a ∘ Sum.inr))

def transform (d : V ℝ) : CartesianRing →+* CartesianRing :=
  eval₂Hom C (Sum.elim (block d Sum.inl) (block d Sum.inr))

lemma read_component (d : V ℝ) (B : Fin 3 → Idx ⊕ Idx) (j : Fin 3) (r : Snapshot) :
    eval (cartVars r) (component d B j) = mirror d (cartVars r ∘ B) j := by
  simp only [component,map_sub,map_mul,eval_C,map_dot,mirror,Pi.sub_apply,eval_X,
    Pi.smul_apply,smul_eq_mul,Function.comp_def]
  ring

lemma read_block (d : V ℝ) (a : Idx → Idx ⊕ Idx) (r : Snapshot) (i : Idx) :
    eval (cartVars r) (block d a i) = Orient.mirrorPair d (cartVars r ∘ a) i := by
  cases i <;> exact read_component d _ _ r

lemma read_back (d : V ℝ) (r : Snapshot) :
    (eval (cartVars r)).comp (transform d) = eval (cartVars (SpanSpace.flip d r)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,transform,eval₂Hom_C,eval_C]
  intro i
  rcases i with i|i <;>
    simp only [RingHom.comp_apply,transform,eval₂Hom_X',eval_X,Sum.elim_inl,Sum.elim_inr,
      cartVars,SpanSpace.flip,Orient.pair]
  · exact read_block d Sum.inl r i
  exact read_block d Sum.inr r i

end
end Three.ChoosePlane
