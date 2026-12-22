import RulerAngular

/-! Two derivatives of the area vector along a preserved collinear family. The accelerations are parallel to the line, so the relative velocities must be parallel to one another. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


lemma At.flow [CharZero E] (w : At m h ℓ S φ) (u : m.Persists S) :
    ∃ F : E → E, Law F ∧ ∀ f, F (φ f)=φ (m.derivative f) := by
  have b : Rule φ (φ ∘ m.derivative) := m.law.post φ
  have d := invariant_set w.valid u
  obtain ⟨F,f,t⟩ := (descend b (fun x v =>
    (w.vanishes _).mpr (d x ((w.vanishes _).mp v)))).total
  exact ⟨F,f,fun x => t _ _ ⟨x,rfl,rfl⟩⟩

lemma At.cross (w : At m h ℓ S φ) {X Y : V Phase}
    (l : ∀ r∈S, (observe (relative r) ∘ X) ×₃ (observe (relative r) ∘ Y)=0) :
    (φ ∘ X) ×₃ (φ ∘ Y)=0 := by
  rw [←map_cross]
  funext i
  apply (w.vanishes _).mpr
  rintro _ ⟨r,k,rfl⟩
  exact congrFun ((map_cross _ X Y).trans (l r k)) i

lemma At.point (w : At m h ℓ S φ) (a : S.Nonempty) :
    x (φ ∘ position)≠0 := by
  obtain ⟨r,i⟩ := a
  intro e
  apply x_ne (w.valid r i)
  rw [←read_q (w.valid r i)]
  funext k
  exact (w.vanishes (position (Sum.inl k))).mp (congrFun e k) _
    (Set.mem_image_of_mem relative i)

lemma At.straight (w : At m h ℓ S φ) (f : Straight S) :
    x (φ ∘ position) ×₃ y (φ ∘ position)=0 := by
  apply w.cross (X:=x position) (Y:=y position)
  intro r i
  change x (observe (relative r) ∘ position) ×₃ y (observe (relative r) ∘ position)=0
  rw [read_q (w.valid _ i)]
  exact f r i

lemma At.accel (w : At m h ℓ S φ) (f : Straight S) :
    let g := φ ∘ m.derivative ∘ velocity
    x (φ ∘ position) ×₃ x g=0 ∧ x (φ ∘ position) ×₃ y g=0 := by
  dsimp only
  constructor
  · apply w.cross (X:=x position) (Y:=x (m.derivative ∘ velocity))
    intro r i
    change x (observe (relative r) ∘ position) ×₃ x (observe (relative r) ∘
      (m.derivative ∘ velocity))=0
    rw [read_q (w.valid _ i),read_a (w.valid _ i)]
    exact (force m (f _ i)).1
  apply w.cross (X:=x position) (Y:=y (m.derivative ∘ velocity))
  intro r i
  change x (observe (relative r) ∘ position) ×₃ y (observe (relative r) ∘
    (m.derivative ∘ velocity))=0
  rw [read_q (w.valid _ i),read_a (w.valid _ i)]
  exact (force m (f _ i)).2

end
end Three.Ruler
