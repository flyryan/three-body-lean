import ScaleFieldVolume

/-! A joint full-measure residual subset for countably many tests. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MeasureTheory MvPolynomial

/-- One dense countable intersection of open sets, also of full volume. -/
def Typical (A : Point → Prop) :=
  ∃ S : Set Point, IsGδ S ∧ Dense S ∧ (∀ᵐ v : Point, v ∈ S) ∧ ∀ v ∈ S, A v

theorem Typical.almost {A : Point → Prop} (h : Typical A) :
    ∀ᵐ v : Point, A v := by
  obtain ⟨_,_,_,g,u⟩ := h
  exact g.mono u

theorem Typical.mono {A B : Point → Prop} (h : Typical A)
    (h' : ∀ v, A v → B v) : Typical B := by
  obtain ⟨S,i,d,b,e⟩ := h
  exact ⟨S,i,d,b,fun v z => h' _ (e v z)⟩

variable {ι : Type} [Countable ι]

theorem many {A : ι → Point → Prop} (h : ∀ i, ImpulseSieve.Abundant (A i)) :
    Typical fun v => ∀ i, A i v := by
  choose p g o d b using h
  let S : ι → Set Point := fun i => {v | eval v (p i) ≠ 0}
  refine ⟨⋂ i, S i, IsGδ.iInter (fun i => (o i).isGδ),dense_iInter_of_isOpen o d,?_,?_⟩
  · simp only [mem_iInter,ae_all_iff]
    exact fun i => nonzero (g i) (o i)
  · exact fun v j i => b i v (mem_iInter.mp j i)

theorem multiple {A : ι → Point → Prop} (h : ∀ i, Typical (A i)) :
    Typical fun v => ∀ i, A i v := by
  choose S g d e b using h
  refine ⟨⋂ i, S i, IsGδ.iInter g,dense_iInter_of_Gδ g d,?_,?_⟩
  · simp only [mem_iInter,ae_all_iff]
    exact e
  · exact fun v j i => b i v (mem_iInter.mp j i)

end
end Three.ScaleField
