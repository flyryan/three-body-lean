import LinePhysicalOrder

/-! At zero angular momentum a stationary shape determinant gives a single Euler family. -/
namespace Three.LinePhysical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder LineAxis Jacobi Ruler Axial LineShape
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E}
  {σ : Edge → ℝ} {F : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {i j k : I}


theorem common [LinearOrder E] [IsStrictOrderedRing E] (d : LineAxis.Frame m h φ F g f σ)
    (w : Ruler.At m h 0 S φ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : LineAxis.change g φ=0) : Euler m S := by
  obtain ⟨t,q,r⟩ := ratio_at d b
  have y (c) (i : c∈S) := alike w q r u i
  obtain ⟨z,j,e⟩ := choose_one (central_finite m) (Tilt.pos_prime w.level p) test
    (fun c i => ⟨_,(y _ i).central (w.level i).1,(criterion (w.level i).1 _).mpr rfl⟩)
  refine ⟨z,j,fun c i => ?_⟩
  rw [←(criterion (w.level i).1 _).mp (e c i)]
  exact y c i

theorem direct [LinearOrder E] [IsStrictOrderedRing E] (d : LineAxis.Frame m h φ F g f σ)
    (w : Ruler.At m h 0 S φ) (q : algebraicRates S) (b : LineAxis.change g φ≠0) :
    Tests m S := by
  obtain ⟨i,j,k,o⟩ := arrange d.sign d.positive
  exact ⟨i,j,k,ordered d w o,LineFrames.test (d.equations.system o) (metric d o)
    (normal_independent d.sign f i j o.distinct) (m.coupling_pos _) (m.coupling_pos _)
    (m.coupling_pos _) b (pin d w q)⟩

end
end Three.LinePhysical
