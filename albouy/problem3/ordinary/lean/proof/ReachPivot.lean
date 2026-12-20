import ReachZero

/-! At a fixed plane the scaled rotation is the center of the kinetic sphere. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


lemma pairing (m : Data) (g : ℝ →+* E) (Q U : Idx → E) (N : V E) :
    weight m g U (rotor N Q)=N ⋆₃ spin m g Q U := by
  rw [Oval.weight,rotor_edge,rotor_edge,rotor_edge,Sphere.spin,Ruler.rot,dot_add,dot_add,
    dot_mul,dot_mul,dot_mul,dot_cycle N,dot_cycle N,dot_cycle N]
  rw [dot_comm (B .x U),dot_comm (B .y U),dot_comm (B .z U)]
  rfl

def pivot (m : Data) (g : ℝ →+* E) (N : V E) (Q : Idx → E) :=
  (g m.mass/weight m g Q Q) • rotor N Q

lemma supported (m : Data) (g : ℝ →+* E) (N : V E) (Q : Idx → E) :
    Flat N (pivot m g N Q) := by
  have h := Sphere.planar N Q
  let b := g m.mass/weight m g Q Q
  change N ⋆₃ (b • Ruler.x (rotor N Q))=0 ∧ N ⋆₃ (b • Ruler.y (rotor N Q))=0
  rw [dot_mul,dot_mul,h.1,h.2,mul_zero]
  exact ⟨rfl,rfl⟩

lemma center (d : Flat N Q) (n : weight m g Q Q≠0)
    (l : spin m g Q U=g m.mass • N) : Center m g Q U (pivot m g N Q) := by
  refine ⟨?_,?_⟩
  · rw [pivot,spinScale,rotorSpin m g d,smul_smul,div_mul_cancel₀ _ n,l]
  intro W j
  rw [pivot,Oval.sym m g W _,Oval.coeff,Oval.sym m g (rotor N Q) W,pairing,j,dot_zero,mul_zero]

end
end Three.Reach
