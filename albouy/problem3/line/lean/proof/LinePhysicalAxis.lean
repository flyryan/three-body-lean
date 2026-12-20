import LineFramesFinal

/-! Work directly with a preserved Cartesian family in a moving mass frame. -/
namespace Three.LinePhysical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder LineAxis Jacobi Ruler Axial LineShape
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E}
  {σ : Edge → ℝ} {F : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {i j k : I}


variable [LinearOrder E] [IsStrictOrderedRing E]

theorem pin (d : LineAxis.Frame m h φ F g f σ) (w : Ruler.At m h 0 S φ)
    (q : algebraicRates S) :
    ¬ LineFlex.Flex F (LineAxis.left g φ) (LineAxis.right g φ)
      (LineAxis.speed g φ) (LineAxis.rate g φ) := by
  rintro ⟨Z,z,t,i,j,b⟩
  have e := d.velocity z t (pinned w q z (d.pin z t i j))
  exact b.elim (fun h => h e.1) (fun h => h e.2)

omit [IsStrictOrderedRing E] in
theorem metric (d : LineAxis.Frame m h φ F g f σ) (l : Route f σ E i j k) :
    LineOrdered.Metric (normal f σ i) (normal f σ j) (charge m i) (charge m j)
      (charge m k) (LineOrdered.product m) :=
  LineOrdered.metric (ι := scalar φ) (LineOrdered.scaled d.source.toFits d.mass) d.sign l

theorem forced (d : LineAxis.Frame m h φ F g f σ) (w : Ruler.At m h 0 S φ)
    (q : algebraicRates S) : LineAxis.change g φ = 0 := by
  by_contra b
  obtain ⟨i,j,k,o⟩ := arrange d.sign d.positive
  exact pin d w q (LineFrames.change (d.equations.system o) (metric d o)
    (normal_independent d.sign f i j o.distinct) (m.coupling_pos _) (m.coupling_pos _)
    (m.coupling_pos _) b)

end
end Three.LinePhysical
