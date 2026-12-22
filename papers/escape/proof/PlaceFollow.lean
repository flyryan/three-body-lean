import PlaceDerivative

/-! The admissible directions of a preserved comparison set are determined by its positions. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop} {C : Set Snapshot}

open MvPolynomial


def ratePoly (t : Edge) (f : R) : Phase := eval₂ sc (frame t (Axial.H t velocity)) f

lemma readRate (i : m.Valid r) (t) (f : R) :
    observe (relative r) (ratePoly t f)=
      eval (pack (bearing t r.1.pair) (Axial.H t r.2.pair)) f := by
  have a := hom (observe (relative r)) t true velocity
  rw [read_v i] at a
  rw [ratePoly,mapped,readFrame,shot i,show observe (relative r) ∘ Axial.H t velocity=_
    from a,show (observe (relative r)).comp sc=RingHom.id ℝ from RingHom.ext (read_scalar i)]
  rfl

lemma follow (s : C ⊆ m.shell h 0) (u : m.Persists C) (a : Match m t C)
    (d : Directions m h t S (admits t S))
    (o : ∀ r∈C, admits t S (bearing t r.1.pair) (Axial.H t r.1.pair)) (i : r∈C) :
    admits t S (bearing t r.1.pair) (Axial.H t r.2.pair) := by
  have y (q) (j : q∈C) (l : Axial.H t q.1.pair≠0) :
      admits t S (bearing t q.1.pair) (Axial.H t q.2.pair) := by
    obtain ⟨b,k⟩ := tilt_real l (a.axes s j true)
    change Axial.H t q.2.pair=b • Axial.H t q.1.pair at k
    rw [k]
    exact d.cone _ _ (o q j) b
  by_cases l : Axial.H t r.1.pair=0
  · by_cases x : Axial.H t r.2.pair=0
    · rw [x,←l]
      exact o r i
    intro f e
    rw [←readRate (s i).1]
    apply through s u i l x
    intro q j b
    rw [readRate (s j).1]
    exact y q j b f e
  exact y r i l

end
end Three.Place
