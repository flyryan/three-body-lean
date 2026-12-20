import SpinReadRates

/-! The diagonal pairing recovers kinetic energy. -/
namespace Three.SpinRead
noncomputable section
open RealPhase RealPhase.Fibre RealPhase.Data ZPlane
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {F : E → E}

namespace Record
variable (r : Record m h ℓ S φ F A g)
include r

lemma speed_eq :
    F (g.site A m h φ).x*F (g.site A m h φ).y+F (g.site A m h φ).r*F (g.site A m h φ).d=
      speed₁ φ ⋆₃ (φ ∘ m.P₁)+speed₂ φ ⋆₃ (φ ∘ m.P₂) := by
  rw [r.dx,r.dy,r.dr,r.dd]
  have p := r.speeds
  unfold Axes.plus Axes.minus
  rw [Axes.pairing _ _ _ _ r.momentum.1 r.momentum.2]
  exact Axes.planar_pair p.1 p.2 (Fibre.Readout.skew m φ)
end Record

theorem Record.energy_eq (r : Record m h ℓ S φ F A g) :
    F (g.site A m h φ).x*F (g.site A m h φ).y+
      F (g.site A m h φ).r*F (g.site A m h φ).d=(g.site A m h φ).speed := by
  have k := r.toAt.energy
  rw [Data.H,map_sub,potential g A m h] at k
  rw [r.speed_eq,←Fibre.kinetic,Body.speed,eq_add_of_sub_eq k];rfl


end
end Three.SpinRead
