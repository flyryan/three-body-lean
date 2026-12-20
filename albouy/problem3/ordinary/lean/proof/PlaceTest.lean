import PlaceFit

/-! A criterion using the energy level, symmetry and the real algebraic set of directions. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}


/-- The test involves the unit directed base and two vectors on the same
allowed altitude line. The altitude velocity is important at a midpoint. -/
structure Test (m : Data) (h : ℝ) (t : Edge) (J : V ℝ → V ℝ → Prop) (r : Snapshot) : Prop where
  valid : m.Valid r
  energy : m.energy r.1 r.2=h
  arms : dist r.1.pair (Axial.left t)=dist r.1.pair (Axial.right t)
  base : B t r.1.pair ×₃ B t r.2.pair=0
  line : Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0
  right : B t r.1.pair ⋆₃ Axial.H t r.2.pair=0
  altitude : J (bearing t r.1.pair) (Axial.H t r.1.pair)
  rate : J (bearing t r.1.pair) (Axial.H t r.2.pair)

lemma Test.route {J : V ℝ → V ℝ → Prop} (i : Test m h t J r) : ∃ T, J (bearing t r.1.pair) T ∧
    (∃ x : ℝ, Axial.H t r.1.pair=x • T) ∧ (∃ y : ℝ, Axial.H t r.2.pair=y • T) := by
  by_cases l : Axial.H t r.1.pair=0
  · exact ⟨_,i.rate,⟨0,l.trans (zero_smul _ _).symm⟩,⟨1,(one_smul _ _).symm⟩⟩
  exact ⟨_,i.altitude,⟨1,(one_smul _ _).symm⟩,tilt_real l i.line⟩

lemma admitted_at (i : r∈S) (t : Edge) :
    admits t S (bearing t r.1.pair) (Axial.H t r.1.pair) := fun _ v => v r i

theorem exact_test [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h 0 S φ) (l : Match m t S) (g : ∃ r∈S, area r≠0)
    (u : m.Persists S) (n : ¬algebraicRates S) (cl : m.algebraicOnEnergy h S) :
    r∈S ↔ Test m h t (admits t S) r := by
  have a := Stretch.axes g w.level l
  constructor
  · intro j
    exact ⟨w.valid _ j,(w.level j).2.1,l.dist r j,l.axes w.level j false,l.axes w.level j true,
      (l.orthogonal w.level j).2.2.1,admitted_at j t,crossing w a u n j⟩
  intro i
  obtain ⟨T,y,d,b⟩ := i.route
  obtain ⟨_,_,z⟩ := travel w a u n l i.valid i.arms y d
  exact landing w a n cl i.valid i.energy (z.access i.valid i.base b)

end
end Three.Place
