import OvalFixed

/-! At an active pair of axes the velocity criterion is exact. On any straight family it applies at every position by choosing the base anew. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


theorem onActive (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (b : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (l : ∀ j, Axial.axis t j q.pair≠0) :
    (q,v)∈S ↔ m.Centered v ∧ m.kinetic v=m.kinetic u ∧
      ∀ j, Axial.axis t j q.pair ×₃ Axial.axis t j v.pair=0 := by
  refine ⟨fun e => ⟨(s e).1.2.2,same (s i) (s e),b.held (q,v) e⟩,?_⟩
  rintro ⟨a,k,g⟩
  refine mix s p b n c i ?_ a k
  intro j
  obtain ⟨x,y⟩ := tilt_real (l j) (g j)
  exact ⟨x,0,by rw [y,zero_smul,add_zero]⟩

theorem onLine (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (f : Ruler.Fixed S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) :
    (q,v)∈S ↔ m.Centered v ∧ m.kinetic v=m.kinetic u ∧ OnLine (q,u) v.pair := by
  refine ⟨fun e => ⟨(s e).1.2.2,same (s i) (s e),(f _ e).2⟩,?_⟩
  rintro ⟨a,k,g⟩
  obtain ⟨t,l⟩ := Ruler.selected (s i).1
  have b : Axes t S := ⟨⟨_,i,l⟩,fun _ j => Ruler.axes (Ruler.x_ne (s j).1)
    (f _ j).1 (f _ j).2.1 (f _ j).2.2 t⟩
  exact (onActive s p b n c i l).mpr
    ⟨a,k,Ruler.axes (Ruler.x_ne (s i).1) (f _ i).1 g.1 g.2 t⟩

end
end Three.Oval
