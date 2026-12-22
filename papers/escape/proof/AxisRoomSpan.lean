import AxisRoomLift

/-! The two vertical derivatives span arbitrary changes of the two radii. -/
namespace Three.AxisRoom
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


lemma variations (a : Motion m g Q U A F Z) (n : ∀ j, axis t j Q≠0)
    (u : ∀ j, Z ∘ (axis t j Q ×₃ axis t j U)=0) :
    Along t (fun j => axis t j Q) (Z ∘ U) ∧
    Along t (fun j => axis t j Q) (Z ∘ (Z ∘ U)) := by
  have d := a.vertical.law
  have e j := next d a.fixed j (u j)
  constructor
  · exact fun j => Symmetry.Gram.Coordinates.proportional (e j) (Umbilic.pos (n j)).ne'
  intro j
  exact Symmetry.Gram.Coordinates.proportional (next d a.fixed j (by rw [e j,dif_zero d]))
    (Umbilic.pos (n j)).ne'

lemma moves (a : Motion m g Q U A F Z) (n : ∀ j, axis t j Q≠0)
    (u : ∀ j, Z ∘ (axis t j Q ×₃ axis t j U)=0) :
    Stretch.Moves g t Q := by
  obtain ⟨v,w⟩ := variations a n u
  intro X l
  obtain ⟨b,c,rfl⟩ := Axial.span v w l a.active a.independent
  exact (a.tangent.scale b).add (a.second.scale c)

theorem radial (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r≠0)
    (p : Match m t S) (k : ∀ r∈S, Fixed t i r)
    (a : Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z) :
    Stretch.Moves (φ.comp sc) t (φ ∘ position) := by
  apply moves a (nondegenerate w n t)
  intro j
  rw [axes w p k]
  exact funext fun _ => a.vertical.fixed _

end
end Three.AxisRoom
