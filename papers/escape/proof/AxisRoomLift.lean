import AxisRoomRotor

/-! Constant cross products lift from real positions and velocities to the generic point. -/
namespace Three.AxisRoom
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma lift (w : Ruler.At m h ℓ S φ) (p : V Phase) (x : V ℝ) :
    φ ∘ p=(φ.comp sc) ∘ x ↔ ∀ r∈S, observe (relative r) ∘ p=x := by
  have e (j) : φ (p j)=φ (sc (x j)) ↔ ∀ r∈S, observe (relative r) (p j)=x j := by
    rw [←sub_eq_zero,←map_sub,value w]
    exact forall_congr' fun r => forall_congr' fun i => by
      rw [map_sub,read_scalar (w.valid r i),sub_eq_zero]
  constructor
  · intro l r i
    exact funext fun j => (e j).mp (congrFun l j) _ i
  intro l
  exact funext fun j => (e j).mpr fun r i => congrFun (l _ i) j

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma axes (w : Ruler.At m h ℓ S φ) (p : Match m t S) (k : ∀ r∈S, Fixed t i r)
    (j : Bool) :
    axis t j (φ ∘ position) ×₃ axis t j (φ ∘ velocity) =
      (φ.comp sc) ∘ (if j=i then (0 : V ℝ) else rotor m t i ℓ) := by
  rw [←Axial.hom,←Axial.hom,←map_cross,lift w]
  intro r u
  rw [map_cross,Axial.hom,Axial.hom,read_q (w.valid r u),read_v (w.valid r u)]
  exact axis_rates (w.level u) p.mass (k _ u) j

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma next (l : Law Z) (q : Z ∘ Q=0) (j : Bool)
    (h : Z ∘ (axis t j Q ×₃ axis t j U)=0) : axis t j Q ×₃ axis t j (Z ∘ U)=0 := by
  rw [dif_cross l,SpinAxis.derivative l q,zero_axis,zero_cross,zero_add,
    Axial.commutes Z l.add l.sub] at h
  exact h

end
end Three.AxisRoom
