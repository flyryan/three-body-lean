import IsoEqualCommon

/-! The three first-order equations for the moving edge Gram matrices. -/
namespace Three.IsoEqual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial IsoJets
variable {R : Type} [CommRing R] {φ : Phase →+* R} {m : Data} {h : ℝ} {r q : Snapshot}
  {S : Set Snapshot} {e f : Edge} {n : ℕ} {ℓ : V ℝ}


variable (m : Data) (w : Same φ invVar)

theorem dlength (e : Edge) : m.derivative (length e)=2*rate e := by
  rw [length,rate,dif_dot m.law,stepB,show m.derivative ∘ position=velocity from funext m.Dq,
    dot_comm (B e velocity),two_mul]

include w

theorem drate (e : Edge) :
    φ (m.derivative (rate e))=φ (speed e)+φ (omega m)*φ (length e) := by
  rw [rate,speed,length,dif_dot m.law,stepB,stepB,
    show m.derivative ∘ position=velocity from funext m.Dq,
    map_add,map_dot,map_dot,along m w,dot_mul,map_dot]

theorem dspeed (e : Edge) :
    φ (m.derivative (speed e))=2*φ (omega m)*φ (rate e) := by
  rw [speed,rate,dif_dot m.law,stepB,map_add,map_dot,map_dot,along m w,mul_dot,dot_mul,
    dot_comm (φ ∘ B e velocity),map_dot]
  ring

end
end Three.IsoEqual
