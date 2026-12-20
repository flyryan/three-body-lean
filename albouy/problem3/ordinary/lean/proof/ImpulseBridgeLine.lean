import ImpulseBridgeRank

/-! Displacement perpendicular to a free velocity, for a shifted launch. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

def impact (A : Point → Point) (t : ℝ) (e : Edge) (p : State) :=
  normal (edgeAt p.2 e) (edgeAt (p.1 + t • A p.2) e)

lemma project_shift (v q a : V ℝ) (s : ℝ) :
    normal v (q+s • a)=normal v q+s • normal v a := by
  rw [normal,normal,normal,dot_add,dot_mul,add_div, mul_div_assoc,add_smul,
    ← smul_smul,smul_sub]
  abel

lemma impact_eq (p : State) (e : Edge) (t : ℝ) :
    impact A t e p = B e p + t • D A e p := by
  rw [impact,PathForce.edge_add,PathForce.edge_smul,project_shift]
  rfl

lemma along (b : Good c A p) (e : Edge) (s : ℝ) :
    impact A s e p ⋆₃ edgeAt (A p.2) e =
      (s + shift A e p) * (D A e p ⋆₃ D A e p) := by
  have z : impact A s e p ⋆₃ edgeAt p.2 e = 0 :=
    (dot_comm _ _).trans (ImpulseGeometry.transverse (b.nonzero e) (edgeAt (p.1+s • A p.2) e))
  have k : impact A s e p ⋆₃ edgeAt (A p.2) e = impact A s e p ⋆₃ D A e p := by
    rw [D,normal,dot_sub,dot_mul,z,mul_zero,sub_zero]
  rw [k,impact_eq,add_dot,mul_dot,shift,add_mul,div_mul_cancel₀ _ (high (b.hi e)).1,add_comm]

lemma norm_impact (b : Good c A p) (e : Edge) (s : ℝ) :
    impact A s e p ⋆₃ impact A s e p =
      ((s + shift A e p)^2 + height A e p) * (D A e p ⋆₃ D A e p) := by
  have ok := (high (b.hi e)).1
  rw [impact_eq,add_dot,dot_add,dot_add,mul_dot,dot_mul,dot_mul,mul_dot,dot_comm (D A e p) (B e p),
    height,shift]
  field_simp
  ring

end
end Three.ImpulseBridge
