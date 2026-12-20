import PlaneReadMeasure

/-! Simultaneous avoidance at every lift of a typical reading. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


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

variable [Countable ι]

theorem avoid (a : compatible n ℓ) (A : Axes n) {b : ι → Phase} (p : ∀ i, b i ∉ equationsOf (slice m h ℓ n)) :
    typical fun w => ∀ r, lift m h ℓ A w r →
      ∀ i, observe (relative r) (b i) ≠ 0 := by
  choose F y k using fun i => projected a A (p i)
  let S : ι → Set Coord := fun i => {w | eval w (F i) ≠ 0}
  have o (i) : IsOpen (S i) := open_good _
  have d (i) : Dense (S i) := dense_good (y i)
  refine ⟨⋂ i, S i, IsGδ.iInter (fun i => (o i).isGδ), dense_iInter_of_isOpen o d,?_,?_⟩
  · simp only [Set.mem_iInter,ae_all_iff]
    exact fun i => volume_good (y i) (o i)
  · exact fun w e z u i => k i w (Set.mem_iInter.mp e i) z u

end
end Three.PlaneRead
