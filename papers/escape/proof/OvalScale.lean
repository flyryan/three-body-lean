import OvalMirror

/-! For any positive target kinetic energy there is one centered velocity for every slope of two nonzero axes. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


variable {w : Bool → V ℝ}

def ray (t : Edge) (w : Bool → V ℝ) (d : ℝ) := arrange t (w false) (d • w true)
def size (m : Data) (u : Triple) (x : Point) :=
  Real.sqrt (weight m (RingHom.id ℝ) u.pair u.pair/weight m (RingHom.id ℝ) x x)
def choice (m : Data) (u : Triple) (t : Edge) (w : Bool → V ℝ) (d : ℝ) :=
  m.body (size m u (ray t w d) • ray t w d)

lemma rayNZ (n : ∀ j, w j≠0) (t : Edge) (d : ℝ) : ray t w d≠0 := by
  intro e
  have a := (base_alt t (w false) (d • w true)).1.symm
  change w false=Axial.axis t false (ray t w d) at a
  exact n false (a.trans (by rw [e,zero_axis]))

lemma choice_energy (a : m.Centered u) (f : u.pair≠0) (n : ∀ j, w j≠0) (t) (d) :
    m.kinetic (choice m u t w d)=m.kinetic u := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero m.mass_pos.ne')
  have x := positive m (RingHom.id ℝ) f
  have y := positive m (RingHom.id ℝ) (rayNZ n t d)
  rw [←ordinary m (show m.Centered (choice m u t w d) from m.body_centered _),
    ←ordinary m a,choice,body_pair,coeff,sym,coeff,←mul_assoc,←sq,size,
    Real.sq_sqrt (div_pos x y).le,div_mul_cancel₀ _ y.ne']

lemma choice_left (m : Data) (u : Triple) (t) (w) (d) :
    B t (choice m u t w d).pair=size m u (ray t w d) • w false := by
  have e := (base_alt t (w false) (d • w true)).1
  rw [choice,body_pair,show B t (_ • _)=_ from Axial.scale _ _ false _,ray]
  exact congrArg (_ • ·) e

lemma choice_right (m : Data) (u : Triple) (t) (w) (d) :
    Axial.H t (choice m u t w d).pair=(size m u (ray t w d)*d) • w true := by
  have e := (base_alt t (w false) (d • w true)).2
  rw [choice,body_pair,show Axial.H t (_ • _)=_ from Axial.scale _ _ true _,ray]
  rw [show Axial.axis t true (arrange t (w false) (d • w true))=d • w true from e,smul_smul]

end
end Three.Oval
