import SpinAxisCross

/-! Transfer identities between the ordinary family and its generic point. -/
namespace Three.SpinAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


variable (w : Ruler.At m h ℓ S φ)
include w

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma value (p : Phase) :
    φ p=0 ↔ ∀ r∈S, observe (relative r) p=0 := by
  rw [←RingHom.mem_ker,w.kernel]
  constructor
  · exact fun v _ i => v _ (Set.mem_image_of_mem relative i)
  rintro v _ ⟨r,i,rfl⟩
  exact v _ i

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma vector (p : V Phase) :
    φ ∘ p=0 ↔ ∀ r∈S, observe (relative r) ∘ p=0 := by
  constructor
  · intro e r i
    exact funext fun a => (value w (p a)).mp (congrFun e a) r i
  intro e
  exact funext fun a => (value w (p a)).mpr (fun r i => congrFun (e r i) a)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma nondegenerate (n : ∃ r∈S, area r≠0) (t : Edge) (i : Bool) :
    axis t i (φ ∘ position)≠0 := by
  rw [←Axial.hom,Ne,vector w]
  obtain ⟨r,j,u⟩ := n
  intro e
  have z := e r j
  rw [Axial.hom,read_q (w.valid r j)] at z
  exact Axial.both u t i z

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma axes_perp (p : Match m t S) :
    axis t false (φ ∘ position) ⋆₃ axis t true (φ ∘ position)=0 := by
  rw [←Axial.hom,←Axial.hom,←map_dot,value w]
  intro r j
  rw [map_dot,Axial.hom,Axial.hom,read_q (w.valid r j)]
  exact Axial.bisector (p.dist r j)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma central (p : Match m t S) (i : Bool) :
    axis t i (φ ∘ position) ×₃ axis t i (φ ∘ (m.derivative ∘ velocity))=0 := by
  rw [←Axial.hom,←Axial.hom,←map_cross,vector w]
  intro r j
  rw [map_cross,Axial.hom,Axial.hom,read_q (w.valid r j),read_a (w.valid r j)]
  exact p.accel j i

end
end Three.SpinAxis
