import LevelChartMeasure

/-! One exceptional polynomial per observation, independent of which real lift is used. -/
namespace Three.LevelChart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {f : Phase} {r : Snapshot}


open MeasureTheory

def typical (A : Coord → Prop) :=
  ∃ S : Set Coord, IsGδ S ∧ Dense S ∧ (∀ᵐ w : Coord, w ∈ S) ∧ ∀ w ∈ S, A w

theorem typical.mono {A B : Coord → Prop} (p : typical A) (j : ∀ w, A w → B w) :
    typical B := by
  obtain ⟨S,k,d,e,t⟩ := p
  exact ⟨S,k,d,e,fun w u => j w (t w u)⟩

theorem typical.meet {A : Coord → Prop} (p : typical A) {z : Coord} {S : Set Coord}
    (j : S ∈ 𝓝 z) : ∃ w ∈ S, A w := by
  obtain ⟨V,_,d,_,k⟩ := p
  obtain ⟨w,e,g⟩ := mem_closure_iff_nhds.mp (d z) _ j
  exact ⟨w,e,k w g⟩

variable {ι : Type} [Countable ι]

theorem avoid {b : ι → Phase} (p : ∀ i, b i ∉ equationsOf (m.shell h ℓ)) :
    typical fun w => ∀ r, lift m h ℓ w r →
      ∀ i, observe (relative r) (b i) ≠ 0 := by
  choose F a k using fun i => projected (p i)
  let S : ι → Set Coord := fun i => {w | eval w (F i) ≠ 0}
  have o (i) : IsOpen (S i) := open_good _
  have d (i) : Dense (S i) := dense_good (a i)
  refine ⟨⋂ i, S i, IsGδ.iInter (fun i => (o i).isGδ), dense_iInter_of_isOpen o d,?_,?_⟩
  · simp only [Set.mem_iInter,ae_all_iff]
    exact fun i => volume_good (a i) (o i)
  · exact fun w e z u i => k i w (Set.mem_iInter.mp e i) z u

end
end Three.LevelChart
