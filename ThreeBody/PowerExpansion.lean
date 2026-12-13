module

public import ThreeBody.PowerTrack

/-! # The uniform second-order expansion of the tidal torque coefficient -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

def Expansion (P : Track) (lam b δ : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 P.T,
    |P.g t - 3*lam - lam * (9*b + (6-12*b) * P.a t) * P.ε -
      lam * (18*b^2 + (24*b-48*b^2) * P.a t +
        (10-30*b+30*b^2) * P.a t^2) * P.ε^2| ≤ δ * P.ε^2

lemma Expansion.mono {P : Track} {lam b δ η : ℝ} (h : Expansion P lam b δ)
    (le : δ ≤ η) : Expansion P lam b η :=
  fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))

end ThreeBody.Release.Power
