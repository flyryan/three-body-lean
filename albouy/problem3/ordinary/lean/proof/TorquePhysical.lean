import TorqueObstruction

/-! The conserved scalar is twice the total energy multiplied by the total mass. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


omit [IsStrictOrderedRing E] in
lemma potential (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r≠0)
    (p : ∀ i, 0<φ (rootVar i)) :
    Oval.weight m (φ.comp sc) (φ ∘ (m.derivative ∘ velocity)) (φ ∘ position)=
    -((φ.comp sc) m.mass)*φ m.U := by
  have v := read_newton w n p
  have e (i) (a : ℝ) (b : m.coupling i=m.G*a) :
      (φ.comp sc) a*factors m φ i*(B i (φ ∘ position) ⋆₃ B i (φ ∘ position))=
        φ (m.grav i) := by
    have t := congrArg φ (m.grav_mul i)
    rw [map_mul,b] at t
    change _=(φ.comp sc) (m.G*a) at t
    rw [map_mul] at t
    have g : B i (φ ∘ position) ⋆₃ B i (φ ∘ position)=φ (rootVar i)^2 := v.length i
    apply mul_right_cancel₀ (p i).ne'
    rw [t,g,factors]
    field_simp [(p i).ne']
  rw [matrix_force,Rigidity.pairing,e .x _ (by rw [coupling,mul_assoc]),
    e .y _ (by rw [coupling,mul_assoc]),e .z _ (by rw [coupling,mul_assoc]),
    m.U_sum,map_add,map_add]

lemma total_energy (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r≠0)
    (p : ∀ i, 0<φ (rootVar i)) :
    energy m (φ.comp sc) (φ ∘ position) (φ ∘ velocity) (φ ∘ (m.derivative ∘ velocity))=
      (φ.comp sc) (2*m.mass*h) := by
  have r := w.energy
  rw [Data.H,map_sub] at r
  unfold energy
  rw [Oval.atWeight w,potential w n p,map_mul φ _ _,map_mul (φ.comp sc) (2*m.mass) h]
  change (φ.comp sc) (2*m.mass)*φ m.T+_=(φ.comp sc) (2*m.mass)*φ (sc h)
  rw [map_mul (φ.comp sc),map_ofNat]
  linear_combination 2*(φ.comp sc) m.mass*r

end
end Three.Torque
