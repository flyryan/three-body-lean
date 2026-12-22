import LineAxisFinal

/-! Recover the real scalar energy, including the three labeled weights -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} [LinearOrder E]


variable (d : Frame m h φ F g f σ)
include d

lemma Frame.potential :
    ((read g m h φ 0).model F).U =
    total fun i => LineReal.pot (scalar φ) (left g φ) (right g φ) (normal f σ i) (charge m i) := by
  simp only [LineReal.pot,d.distance]
  rfl

lemma Frame.kinetic :
    size (F ∘ X g φ) (F ∘ Y g φ) = speed g φ ^ 2 + rate g φ ^ 2 := by
  rw [size,d.source.rates.1,d.source.rates.2,d.vel_vectors.1,d.vel_vectors.2,
    mul_dot,mul_dot,dot_mul,dot_mul,norm,mul_one,mul_one,sq,sq]

theorem Frame.energy [CharZero E] :
    speed g φ ^ 2 + rate g φ ^ 2 =
    2 * (scalar φ h + total fun i =>
      LineReal.pot (scalar φ) (left g φ) (right g φ) (normal f σ i) (charge m i)) := by
  rw [←d.kinetic,d.source.energy_eq 0,d.potential]

end
end Three.LineAxis
