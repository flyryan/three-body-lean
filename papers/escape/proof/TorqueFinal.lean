import TorqueRealize

/-! Necessary equations for a physical family with at least three position constraints in a fixed plane. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


theorem conditions (w : Ruler.At m h ℓ S φ) (v : m.Persists S)
    (n : ∃ r∈S, area r≠0) (p : ∀ i, 0<φ (rootVar i)) (l : ℓ≠0)
    (b : ¬m.isosceles S) (t : ¬algebraicRates S)
    (d : 3≤(positionEquations S).height)
    (h₁ : ∀ r∈S, Frame.inPlane ℓ r) :
    let g := φ.comp sc
    let Q := φ ∘ position
    let A := φ ∘ (m.derivative ∘ velocity)
    let o := g ∘ ℓ
    ∃ F Z, Round.Sheet m g Q (φ ∘ velocity) A F Z o ∧ ∃ a C,
      Form m g Q o a C ∧ (a=0 ∨ h=0) ∧ Oval.weight m g C (rotor o Q)≠0 ∧
      Oval.weight m g C (amended m g Q A a)=0 ∧
      Oval.weight m g C (rotor o (amended m g Q A a))=0 := by
  obtain ⟨F,Z,j⟩ := realize w v n p l b t d h₁
  obtain ⟨a,C,f⟩ := Round.profile j
  obtain ⟨e,z⟩ := obstruction j f (by
    rw [total_energy w n p]; exact fun _ r => r.fixed _)
  refine ⟨F,Z,j,a,C,f,?_,z⟩
  refine e.imp_right (fun x => ?_)
  rw [total_energy w n p,map_eq_zero_iff _ (φ.comp sc).injective] at x
  exact (mul_eq_zero.mp x).resolve_left (mul_ne_zero (by norm_num) m.mass_pos.ne')

end
end Three.Torque
