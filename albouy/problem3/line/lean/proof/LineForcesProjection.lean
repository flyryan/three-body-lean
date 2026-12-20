import LineForcesEnergy

/-! Each physical term projects to its signed normal times the inverse square -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} [LinearOrder E]


variable (d : Frame m h φ F g f σ)
include d

lemma Frame.part (i : I) (t : E) (k : ℝ)
    (z : scalar φ k = scalar φ (σ (Mix.edge i)) * t) :
    n φ ⋆₃ pull (g.dir i) (g.alt i) (scalar φ (charge m i)) (radius φ i) t
      (X g φ) (Y g φ) =
    scalar φ k * scalar φ (charge m i) /
      LineReal.gap (scalar φ) (left g φ) (right g φ) (normal f σ i)^2 := by
  have l : radius φ i ≠ 0 := Place.radius φ _
  rw [Jacobi.projection,d.distance,z]
  change t * (scalar φ (charge m i) / radius φ i ^ 3) *
    (g.dir i * left g φ + g.alt i * right g φ) = _
  rw [d.readings]
  field_simp

lemma Frame.force (u : I → E) (k : I → ℝ)
    (z : ∀ i, scalar φ (k i) = scalar φ (σ (Mix.edge i)) * u i) :
    n φ ⋆₃ (-(read g m h φ 0).field u) =
    total (fun i => -(scalar φ (k i) * scalar φ (charge m i) /
      LineReal.gap (scalar φ) (left g φ) (right g φ) (normal f σ i)^2)) := by
  have q (i : I) := d.part i (u i) (k i) (z i)
  rw [neg_dot,Jacobi.System.field,Umbilic.total,dot_add,dot_add,Umbilic.total]
  unfold charge at q
  simp only [Jacobi.System.a,Jacobi.System.b,Jacobi.System.k,Jacobi.read,charge,q]
  ring

end
end Three.LineAxis
