import OvalScale

/-! When both directions are available and there is positive kinetic energy, real slopes give distinct actual velocities. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


variable {w : Bool → V ℝ}

lemma choice_along (m : Data) (u : Triple) (t) (w) (d) : Along t w (choice m u t w d).pair := by
  rintro (_|_)
  · exact ⟨_,choice_left _ _ _ _ _⟩
  exact ⟨_,choice_right _ _ _ _ _⟩

lemma choice_inj (m : Data) (f : u.pair≠0) (n : ∀ j, w j≠0) (t) :
    Function.Injective (choice m u t w) := by
  intro a b e
  have l := congrArg (fun v : Triple => B t v.pair) e
  have h := congrArg (fun v : Triple => Axial.H t v.pair) e
  rw [choice_left,choice_left] at l
  rw [choice_right,choice_right,smul_left_injective ℝ (n false) l] at h
  have x := positive m (RingHom.id ℝ) f
  have y := positive m (RingHom.id ℝ) (rayNZ n t b)
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (div_pos x y)).ne'
    (smul_left_injective ℝ (n true) h)

def Full (S : Set Snapshot) (q : Triple) :=
  ∃ g : ℝ → Triple, Function.Injective g ∧ ∀ x, (q,g x)∈S

theorem Full.infinite (f : Full S q) : Set.Infinite {v : Triple | (q,v)∈S} := by
  obtain ⟨g,i,h⟩ := f
  apply (Set.infinite_range_of_injective i).mono
  rintro _ ⟨x,rfl⟩
  exact h x

lemma continuum (a : m.Centered u) (f : u.pair≠0) (n : ∀ j, w j≠0)
    (y : ∀ v : Triple, m.Centered v → m.kinetic v=m.kinetic u → Along t w v.pair → (q,v)∈S) :
    Full S q :=
  ⟨_,choice_inj m f n t,fun d =>
    y _ (m.body_centered _) (choice_energy a f n t d) (choice_along _ _ _ _ _)⟩

end
end Three.Oval
