import CircleScale

/-! The angular condition at one triangle is enough at the generic point. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


lemma tilt (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r ⋆₃ ℓ≠0) :
    across m (φ.comp sc) (φ ∘ position) (φ ∘ velocity) := by
  obtain ⟨r,k,t⟩ := n
  intro l
  have e : φ ∘ normalXY=pole (φ ∘ position) := by rw [normalXY,map_cross];rfl
  have i : Sphere.spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)=φ ∘ (sc ∘ (m.mass • ℓ)) := w.value
  rw [←e,i,←map_dot] at l
  have y := (w.vanishes _).mp l _ (Set.mem_image_of_mem relative k)
  rw [map_dot,read_area (w.valid _ k),
    show observe (relative r) ∘ (sc ∘ (m.mass • ℓ))=m.mass • ℓ from funext fun _ => read_scalar (w.valid _ k) _,
    dot_mul] at y
  exact mul_ne_zero m.mass_pos.ne' t y

end
end Three.Circle
