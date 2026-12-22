import ImpulseBridgeLine

/-! Every shifted free path stays collision-free and the rational expression represents the projected impulse. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

lemma Good.avoids (b : Good c A p) (e : Edge) (s : ℝ) :
    impact A s e p ≠ 0 := by
  have j : ((s+shift A e p)^2+height A e p)*(D A e p ⋆₃ D A e p) ≠ 0 :=
    mul_ne_zero (Impulse.base_pos (b.base e) s).ne' (high (b.hi e)).1
  intro w
  apply j
  rw [← norm_impact b e s,w,zero_dot]

lemma Good.apart_at (b : Good c A p) (s t : ℝ) (e : Edge) :
    edgeAt (p.1 + s • A p.2 + t • p.2) e ≠ 0 := by
  intro n
  apply b.avoids e s
  rw [PathForce.edge_add,PathForce.edge_smul] at n
  have j := eq_neg_of_add_eq_zero_left n
  rw [impact,j,← neg_smul,normal,dot_mul,mul_div_cancel_right₀ _ (self_ne (b.nonzero e)),
    sub_self]

def projected (c : Edge → ℝ) (A : Point → Point) (s : ℝ) (e : Edge) (p : State) :=
  weight c e p * (2 * (impact A s e p ⋆₃ edgeAt (A p.2) e)) /
    (impact A s e p ⋆₃ impact A s e p)

lemma represent (b : Good c A p) (s : ℝ) (e : Edge) :
    projected c A s e p = term c A s e p := by
  rw [projected,along b,norm_impact b,← mul_assoc,← mul_assoc,
    mul_div_mul_right _ _ (high (b.hi e)).1,term,mul_assoc]

end
end Three.ImpulseBridge
