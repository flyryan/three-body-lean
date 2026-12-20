import OvalFull

/-! At a realized configuration the only possible sizes of a velocity fiber are one, two and the continuum. The two-element alternative can only occur at a midpoint. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


def PairOnly (m : Data) (S : Set Snapshot) (q u : Triple) :=
  back m u≠u ∧ ∀ v : Triple, (q,v)∈S ↔ v=u ∨ v=back m u

theorem fiber (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S) (i : (q,u)∈S) :
    (q,back m u)∈S ∧
    ((u.pair=0 ∧ ∀ v, (q,v)∈S ↔ v=u) ∨
      (u.pair≠0 ∧ Axial.H t q.pair=0 ∧ (∀ v, (q,v)∈S → Axial.H t v.pair=0) ∧
        PairOnly m S q u) ∨ (u.pair≠0 ∧ Full S q)) := by
  refine ⟨reverse s p a n c i,?_⟩
  by_cases e : u.pair=0
  · exact Or.inl ⟨e,still s i e⟩
  right
  by_cases z : Axial.H t q.pair=0
  · by_cases k : ∀ v, (q,v)∈S → Axial.H t v.pair=0
    · exact Or.inl ⟨e,z,k,separate m e,onZeroRate s p a n c i e k⟩
    push Not at k
    obtain ⟨v,b,l⟩ := k
    exact Or.inr ⟨e,manyCross s p a n c b l⟩
  have l : ∀ j, Axial.axis t j q.pair≠0 := by
    rintro (_|_)
    · exact base_ne (s i).1 t
    exact z
  exact Or.inr ⟨e,manyActive s p a n c i e l⟩

theorem straight_full (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (a : Ruler.Fixed S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (l : u.pair≠0) : Full S q := by
  obtain ⟨t,y⟩ := Ruler.selected (s i).1
  have b : Axes t S := ⟨⟨_,i,y⟩,fun _ j => Ruler.axes (Ruler.x_ne (s j).1)
    (a _ j).1 (a _ j).2.1 (a _ j).2.2 t⟩
  exact manyActive s p b n c i l y

end
end Three.Oval
