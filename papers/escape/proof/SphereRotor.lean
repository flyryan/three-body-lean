import SphereAdjust

/-! An in-plane rotation has nonzero angular momentum at every admissible position, including lineups. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {N : V E} {e : V ℝ} {u : Triple} {κ : Link g (RingHom.id ℝ)}


def rotor (N : V E) (Q : Idx → E) := pack (N ×₃ Ruler.x Q) (N ×₃ Ruler.y Q)

lemma planar (N : V E) (Q : Idx → E) : Flat N (rotor N Q) := by
  constructor
  · exact (dot_comm _ N).symm.trans (cross_dot_l N (Ruler.x Q))
  exact (dot_comm _ N).symm.trans (cross_dot_l N (Ruler.y Q))

lemma rotor_edge (N : V E) (Q : Idx → E) (j) : B j (rotor N Q)=N ×₃ B j Q := by
  cases j
  · rfl
  · rfl
  exact (cross_sum N (Ruler.x Q) (Ruler.y Q)).symm

lemma Flat.side (a : Flat N Q) (j : Edge) : N ⋆₃ B j Q=0 := by
  cases j
  · exact a.1
  · exact a.2
  change N ⋆₃ (Ruler.x Q+Ruler.y Q)=0
  rw [dot_add,a.1,a.2,zero_add]

lemma rotorSpin (m : Data) (g : ℝ →+* E) (a : Flat N Q) :
    spin m g Q (rotor N Q)=weight m g Q Q • N := by
  have i (j : Edge) : B j Q ×₃ B j (rotor N Q)=(B j Q ⋆₃ B j Q) • N := by
    rw [rotor_edge,double_cross,dot_comm (B j Q) N,a.side,zero_smul,sub_zero]
  change g (m.m₁*m.m₂) • (B .x Q ×₃ B .x (rotor N Q))+
    g (m.m₂*m.m₃) • (B .y Q ×₃ B .y (rotor N Q))+
    g (m.m₁*m.m₃) • (B .z Q ×₃ B .z (rotor N Q))=_
  rw [i,i,i,smul_smul,smul_smul,smul_smul,←add_smul,←add_smul]
  rfl

lemma nonzeroRotor (m : Data) (l : e≠0) (a : Flat e x) (p : Ruler.x x≠0) :
    spin m (RingHom.id ℝ) x (rotor e x)≠0 := by
  have k : x≠0 := fun n => p (by rw [n];rfl)
  rw [rotorSpin m _ a]
  exact smul_ne_zero (Oval.positive m _ k).ne' l

end
end Three.Sphere
