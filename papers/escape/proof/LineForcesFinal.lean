import LineForcesProjection

/-! All physical frame hypotheses imply the ordered real laws and velocity variation -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} [LinearOrder E]


lemma Frame.accelerations (d : Frame m h φ F g f σ) :
    F (speed g φ) = total (fun i => LineReal.ax (scalar φ)
      (left g φ) (right g φ) (normal f σ i) (charge m i)) ∧
    F (rate g φ) = total (fun i => LineReal.ay (scalar φ)
      (left g φ) (right g φ) (normal f σ i) (charge m i)) := by
  have a := d.source.accel 0
  rw [d.source.rates.1,d.source.rates.2] at a
  rw [speed,rate,dif_dot d.source.law,dif_dot d.source.law,d.fixed,zero_dot,zero_dot,
    zero_add,zero_add,a.1,a.2]
  exact ⟨d.force g.dir (fun i => (normal f σ i).re) (fun i => (projections d.mass σ i).1),
    d.force g.alt (fun i => (normal f σ i).im) (fun i => (projections d.mass σ i).2)⟩

theorem Frame.equations [CharZero E] (d : Frame m h φ F g f σ) :
    Rows (scalar φ) (left g φ) (right g φ) (speed g φ) (rate g φ) F m h f σ :=
  ⟨d.source.law,d.source.real,d.sign,d.positive,d.dates.1,d.dates.2,d.energy,
    d.accelerations.1,d.accelerations.2⟩

def change (g : Mix E) (φ : Phase →+* E) := left g φ * rate g φ - right g φ * speed g φ

theorem Frame.freedom [IsStrictOrderedRing E] (d : Frame m 0 φ F g f σ)
    (k : change g φ ≠ 0) :
    LineFlex.Flex F (left g φ) (right g φ) (speed g φ) (rate g φ) :=
  d.equations.change k

end
end Three.LineAxis
